/-
The direct images of the skyscraper sheaves on the nested Hilbert schemes of the plane.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.DiagramFlags
import Canon.Lemmas.FurtherNotions.HilbertAction.DirectImageLocal
import Canon.Lemmas.FurtherNotions.HilbertAction.LocalIsomorphisms

/-!
# The direct images of the skyscraper sheaves

Over the fibres only one member of the cover contains a fixed point, so that the Čech complex of the
skyscraper sheaf at this point has one term.

## Main results

* `Supplements.HilbertKTheory.sum_directImage_skyscraper`: the direct image of the skyscraper
  sheaf at a pair of diagrams is that at the larger diagram.
-/

noncomputable section

open CategoryTheory Limits

namespace Supplements.HilbertKTheory

open Functions Site YoungDiagram FinsetComplex

/-! ### Complexes with one term -/

section

variable {ι C : Type*} [Fintype ι] [Category* C] [Abelian C] {G : Finset ι ⥤ C} {j : ι}
  (h : ∀ s : Finset ι, s ≠ {j} → IsZero (G.obj s))

include h

theorem isZero_obj_of_singleton {n : ℕ} (hn : n ≠ 0) : IsZero (obj G n) :=
  (IsZero.iff_id_eq_zero _).2 <| Pi.hom_ext _ _ fun s => (h s.1 fun hs => hn <|
    Nat.succ_injective (s.2.symm.trans (by rw [hs, Finset.card_singleton]))).eq_of_tgt _ _

theorem nonempty_obj_iso_of_singleton : Nonempty (obj G 0 ≅ G.obj {j}) := by
  classical
  let s : Simplex ι 0 := ⟨{j}, Finset.card_singleton j⟩
  refine ⟨{ hom := Pi.π _ s
            inv := Pi.lift fun s' => if hs : s = s' then
              G.map (eqToHom (congrArg Subtype.val hs)) else 0
            hom_inv_id := Pi.hom_ext _ _ fun s' => ?_
            inv_hom_id := by rw [Pi.lift_π, dif_pos rfl, eqToHom_refl, G.map_id] }⟩
  by_cases hs : s = s'
  · subst hs
    rw [Category.assoc, Pi.lift_π, dif_pos rfl, eqToHom_refl, G.map_id, Category.comp_id,
      Category.id_comp]
  · exact (h s'.1 fun h' => hs (Subtype.ext h'.symm)).eq_of_tgt _ _

theorem isZero_homology_of_singleton [LinearOrder ι] {n : ℕ} (hn : n ≠ 0) :
    IsZero ((complex G).homology n) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_obj_of_singleton h hn)

theorem nonempty_homology_iso_of_singleton [LinearOrder ι] :
    Nonempty ((complex G).homology 0 ≅ G.obj {j}) := by
  have h0 : (complex G).d ((ComplexShape.up ℕ).prev 0) 0 = 0 := (complex G).shape _ _ (by simp)
  have h1 : (complex G).d 0 ((ComplexShape.up ℕ).next 0) = 0 := by
    rw [CochainComplex.next]
    exact (isZero_obj_of_singleton h one_ne_zero).eq_of_tgt _ _
  obtain ⟨i⟩ := nonempty_obj_iso_of_singleton h
  exact ⟨(ShortComplex.HomologyData.ofZeros ((complex G).sc 0) h0 h1).left.homologyIso ≪≫ i⟩

end

/-! ### The skyscraper sheaves as quotients of the structure sheaf -/

namespace FixedFlag

variable {s : Finset ℕ} (c : FixedFlag s) {A : Site s}

/-- The value of functions at the fixed point. -/
def value : structureSheaf s ⟶ c.skyscraper := c.isSubsheaf_vanishing.proj

theorem value_eq_zero {x : (structureSheaf s).obj A} :
    c.value.app A x = 0 ↔ ∀ h : A.chart ⊆ c.frames, c.eval (res h x.1) = 0 :=
  c.isSubsheaf_vanishing.proj_eq_zero

/-- The sections of a skyscraper sheaf are the values of constants in the degree zero. -/
theorem exists_value_eq (y : c.skyscraper.obj A) : ∃ a : ℂ, (A.weight ≠ 0 → a = 0) ∧
    ∀ x : (structureSheaf s).obj A, x.1 = a • 1 → c.value.app A x = y := by
  obtain ⟨y, rfl⟩ := c.isSubsheaf_vanishing.proj_surjective A y
  by_cases hA : A.chart ⊆ c.frames
  · refine ⟨c.eval (res hA y.1), fun hw => c.eval_eq_zero hw (res_mem_piece hA y.2), fun x hx =>
      sub_eq_zero.1 ((map_sub _ _ _).symm.trans (c.value_eq_zero.2 fun h => ?_))⟩
    show c.eval (res h (x.1 - y.1)) = 0
    rw [hx, map_sub, map_smul, map_one, map_sub, map_smul, map_one, smul_eq_mul, mul_one, sub_self]
  · exact ⟨0, fun _ => rfl, fun x _ => (c.value_eq_zero.2 fun h => absurd h hA).trans
      (c.value_eq_zero.2 fun h => absurd h hA).symm⟩

end FixedFlag

/-- A surjective map is an isomorphism of the quotient by its kernel. -/
theorem IsSubsheaf.exists_bijective {s : Finset ℕ} {F G : Site s ⥤ ModuleCat.{0} ℂ}
    {p : ∀ A, Submodule ℂ (F.obj A)} (hp : IsSubsheaf F p) (φ : F ⟶ G)
    (hφ : ∀ A, Function.Surjective (φ.app A)) (h : ∀ A x, φ.app A x = 0 ↔ x ∈ p A) :
    ∃ ψ : hp.quotient ⟶ G, ∀ A, Function.Bijective (ψ.app A) := by
  refine ⟨{ app := fun A => ModuleCat.ofHom ((p A).liftQ (φ.app A).hom fun x hx => (h A x).2 hx)
            naturality := fun A B k => ModuleCat.hom_ext <| LinearMap.ext fun x => ?_ },
    fun A => ⟨?_, fun y => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact app_map k x
  · refine (injective_iff_map_eq_zero ((p A).liftQ (φ.app A).hom _)).2 fun x hx => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (Submodule.Quotient.mk_eq_zero _).2 ((h A x).1 hx)
  · obtain ⟨x, rfl⟩ := hφ A y
    exact ⟨Submodule.Quotient.mk x, rfl⟩

/-! ### The fibres over a chart -/

variable {d : ℕ}

/-- The restriction of functions to the fibres over a chart. -/
def fibreRes (S : Finset (Frame d)) (hS : S.Nonempty) (A : Site {d + 1}) :
    (structureSheaf {d + 1}).obj A →ₗ[ℂ] (structureSheaf {d, d + 1}).obj (fibreSite S hS A) :=
  (res (Finset.subset_union_right (s₁ := S.image Subtype.val))).toLinearMap.restrict
    fun _ hf => res_mem_piece Finset.subset_union_right hf

theorem fibreRes_val (S : Finset (Frame d)) (hS : S.Nonempty) (A : Site {d + 1})
    (f : (structureSheaf {d + 1}).obj A) :
    (fibreRes S hS A f).1 = res (Finset.subset_union_right (s₁ := S.image Subtype.val)) f.1 :=
  rfl

theorem fibreRes_map (S : Finset (Frame d)) (hS : S.Nonempty) {A B : Site {d + 1}} (f : A ⟶ B)
    (x : (structureSheaf {d + 1}).obj A) :
    fibreRes S hS B ((structureSheaf _).map f x) =
      (structureSheaf _).map (fibreHom hS hS (subset_refl S) f) (fibreRes S hS A x) :=
  Subtype.ext <| by
    rw [fibreRes_val, structureSheaf_map, structureSheaf_map, fibreRes_val, map_mul, res_res]
    exact congrArg (· * _) (res_res _ _ _).symm

/-- The values of functions on the Hilbert scheme at a point of the nested one. -/
def fibreValue (c : FixedFlag {d, d + 1}) (S : Finset (Frame d)) :
    structureSheaf {d + 1} ⟶ (cechSystem c.skyscraper).obj S where
  app A := ModuleCat.ofHom (X := (structureSheaf {d + 1}).obj A) <|
    LinearMap.pi fun hS : PLift S.Nonempty =>
      (c.value.app (fibreSite S hS.down A)).hom ∘ₗ fibreRes S hS.down A
  naturality A B f := ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun hS => by
    refine Eq.trans ?_ (cechSystem_map_apply (F := c.skyscraper) (S := S) f
      (fun hS => c.value.app _ (fibreRes S hS.down A x)) hS).symm
    rw [← app_map, ← fibreRes_map]
    rfl

theorem surjective_fibreValue (c : FixedFlag {d, d + 1}) (S : Finset (Frame d)) (A : Site {d + 1}) :
    Function.Surjective ((fibreValue c S).app A) := fun y => by
  by_cases hS : S.Nonempty
  · obtain ⟨a, ha, h⟩ := c.exists_value_eq (y ⟨hS⟩)
    have h' : a • 1 ∈ piece A.chart A.weight := by
      by_cases hw : A.weight = 0
      · rw [hw]
        exact Submodule.smul_mem _ _ one_mem_piece
      · rw [ha hw, zero_smul]
        exact zero_mem _
    refine ⟨ofFunction h' rfl, funext fun _ => h _ ?_⟩
    refine (fibreRes_val S hS A _).trans ?_
    rw [ofFunction_val, map_smul, map_one]
  · exact ⟨0, funext fun h => absurd h.down hS⟩

/-- The cells of a diagram as a member of the cover. -/
def cellsFrame (ν : ofCard d) : Frame d :=
  ⟨ν.1.cells, Finset.mem_powersetCard.2 ⟨fun b hb => by
    have h1 := fst_lt_card_of_mem ((mem_cells _).mp hb)
    have h2 := snd_lt_card_of_mem ((mem_cells _).mp hb)
    rw [mem_ofCard.1 ν.2] at h1 h2
    exact Finset.mem_Iic.2 ⟨h1.le, h2.le⟩, mem_ofCard.1 ν.2⟩⟩

variable {p : (ν : ofCard d) × ν.1.upperCovers}

/-- The members of the cover that contain a fixed point. -/
theorem fibreSite_subset_iff {S : Finset (Frame d)} (hS : S.Nonempty) {A : Site {d + 1}} :
    (fibreSite S hS A).chart ⊆ (coverFlag p).frames ↔
      S = {cellsFrame p.1} ∧ A.chart ⊆ (diagramFlag (upperDiagram p)).frames := by
  rw [frames_diagramFlag]
  refine ⟨fun h => ⟨?_, fun B hB => ?_⟩, ?_⟩
  · refine Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨hS, fun B hB => Subtype.ext ?_⟩
    refine (mem_frames_coverFlag.1 (h (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ hB)))).resolve_right fun h' => ?_
    have h1 := (Finset.mem_powersetCard.1 B.2).2
    rw [h', card_cells_upper p] at h1
    lia
  · refine Finset.mem_singleton.2 ((mem_frames_coverFlag.1 (h (Finset.mem_union_right _ hB)))
      |>.resolve_left fun h' => ?_)
    have h1 := Finset.mem_singleton.1 (A.image_card ▸ Finset.mem_image_of_mem Finset.card hB)
    have h2 : p.1.1.cells.card = d := mem_ofCard.1 p.1.2
    rw [h', h2] at h1
    lia
  · rintro ⟨rfl, hA⟩ B hB
    rw [mem_frames_coverFlag]
    rcases Finset.mem_union.1 hB with hB | hB
    · rw [Finset.image_singleton, Finset.mem_singleton] at hB
      exact .inl hB
    · exact .inr (Finset.mem_singleton.1 (hA hB))

theorem fibreValue_eq_zero (A : Site {d + 1}) (x : (structureSheaf {d + 1}).obj A) :
    (fibreValue (coverFlag p) {cellsFrame p.1}).app A x = 0 ↔
      x ∈ (diagramFlag (upperDiagram p)).vanishing A := by
  have hS := Finset.singleton_nonempty (cellsFrame p.1)
  have h0 : (fibreValue (coverFlag p) {cellsFrame p.1}).app A x = 0 ↔
      (coverFlag p).value.app _ (fibreRes _ hS A x) = 0 :=
    ⟨fun h => congrFun h ⟨hS⟩, fun h => funext fun _ => h⟩
  have h1 := (fibreSite_subset_iff (p := p) hS (A := A)).trans (and_iff_right rfl)
  have h2 (h' : (fibreSite {cellsFrame p.1} hS A).chart ⊆ (coverFlag p).frames) :
      (coverFlag p).eval (res h' (fibreRes _ hS A x).1) =
        (diagramFlag (upperDiagram p)).eval (res (h1.1 h') x.1) := by
    rw [fibreRes_val, res_res]
    refine DFunLike.congr_fun
      (f := (coverFlag p).eval.comp (res (Finset.subset_union_right.trans h')))
      (g := (diagramFlag (upperDiagram p)).eval.comp (res (h1.1 h')))
      (algHom_ext fun B m b => ?_) x.1
    rw [AlgHom.comp_apply, AlgHom.comp_apply, res_coeff, res_coeff, FixedFlag.eval_coeff,
      FixedFlag.eval_coeff]
  rw [h0, FixedFlag.value_eq_zero]
  exact ⟨fun hf h' => (h2 (h1.2 h')).symm.trans (hf _), fun hf h' => (h2 h').trans (hf _)⟩

theorem isZero_cechSystem_skyscraper (S : Finset (Frame d)) (hS : S ≠ {cellsFrame p.1}) :
    IsZero ((cechSystem (coverFlag p).skyscraper).obj S) := by
  refine Functor.isZero _ fun A => ?_
  have h0 (x : ((cechSystem (coverFlag p).skyscraper).obj S).obj A) : x = 0 := by
    obtain ⟨x, rfl⟩ := surjective_fibreValue _ _ _ x
    refine funext fun h => (coverFlag p).value_eq_zero.2 fun h' => ?_
    exact absurd ((fibreSite_subset_iff h.down).1 h').1 hS
  have : Subsingleton (((cechSystem (coverFlag p).skyscraper).obj S).obj A) :=
    ⟨fun x y => (h0 x).trans (h0 y).symm⟩
  exact ModuleCat.isZero_of_subsingleton _

variable {K : Type*} [Field K] {q t : K}

attribute [local instance] frameOrder

/-- **The direct images of the skyscraper sheaf at a pair of diagrams** have the class of the
skyscraper sheaf at the larger diagram. -/
theorem sum_directImage_skyscraper (p : (ν : ofCard d) × ν.1.upperCovers) :
    ∑ᶠ i : ℕ, (-1 : ℤ) ^ i • sheafClass q t (directImage i (coverFlag p).skyscraper) =
      sheafClass q t (diagramFlag (upperDiagram p)).skyscraper := by
  have h0 := isZero_cechSystem_skyscraper (p := p)
  have hsky := (diagramFlag (upperDiagram p)).isCoherent_skyscraper
  rw [finsum_eq_single _ 0 fun i hi => ?_, pow_zero, one_smul]
  · obtain ⟨i⟩ := nonempty_homology_iso_of_singleton h0
    obtain ⟨ψ, hψ⟩ := (diagramFlag (upperDiagram p)).isSubsheaf_vanishing.exists_bijective _
      (surjective_fibreValue _ _) fibreValue_eq_zero
    have h1 (A : Site {d + 1}) : Function.Bijective ((ψ ≫ i.inv).app A) :=
      (i.symm.app A).toLinearEquiv.bijective.comp (hψ A)
    refine ((isAdditive_sheafClass _).eq_of_bijective hsky ?_ (ψ ≫ i.inv) h1).symm
    exact isCoherent_of_isoOver fun A => ⟨_, hsky, ⟨(IsoOver.ofBijective _ h1 A.chart).symm⟩⟩
  · have h1 (A : Site {d + 1}) (x : (directImage i (coverFlag p).skyscraper).obj A) : x = 0 :=
      (ModuleCat.subsingleton_of_isZero
        ((Functor.isZero_iff _).1 (isZero_homology_of_singleton h0 hi) A)).elim _ _
    rw [(isAdditive_sheafClass _).eq_zero (isCoherent_of_eq_zero h1) h1, smul_zero]

end Supplements.HilbertKTheory

end
