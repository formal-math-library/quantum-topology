import Canon.Lemmas.CategoryTheory.Triangulated.CompactLocalizing
import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.CategoryTheory.Triangulated.Yoneda

/-!
# The colimit of an exhausting sequence

Let `a n : W n ⟶ X` be compatible with a sequence `W` in a triangulated category with countable
coproducts.  If homological functors whose elements on coproducts are supported on finitely many
summands detect zero objects, and each turns `a n` into an isomorphism in every degree for large
`n`, then `X` is the cone of one minus the shift of the sequence.  A homological functor with
finitely supported elements that vanishes on all stages vanishes at the cone, so bounds on the
homology of the stages pass to `X`.

## Main results

* `CategoryTheory.Triangulated.CompactLocalizing.exists_triangle_of_eventually_isIso`
* `CategoryTheory.Triangulated.CompactLocalizing.isZero_of_triangle_oneSubShift`
-/

universe w v v' u

open CategoryTheory Limits Pretriangulated Opposite

namespace CategoryTheory.Triangulated.CompactLocalizing

variable {C : Type u} [Category.{v} C] [HasShift C ℤ] [HasZeroObject C] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasCoproducts.{w} C]
  {W : ℕ → C} (t : ∀ n, W n ⟶ W (n + 1)) {X : C} (a : ∀ n, W n ⟶ X)

/-- Every element of `F` at the coproduct of `W` is the sum of finitely many of its components. -/
def HasFiniteSupports (F : C ⥤ AddCommGrpCat.{v'}) (W : ℕ → C) : Prop :=
  ∀ x : F.obj (∐ fun n : ULift.{w} ℕ => W n.down), ∃ s : Finset (ULift.{w} ℕ),
    x = ∑ j ∈ s, F.map (proj (fun n : ULift.{w} ℕ => W n.down) j ≫
      Sigma.ι (fun n : ULift.{w} ℕ => W n.down) j) x

variable {t} {F : C ⥤ AddCommGrpCat.{v'}} [F.Additive]

omit [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- One minus the shift is injective on finitely supported elements. -/
theorem HasFiniteSupports.eq_zero_of_map_oneSubShift (hF : HasFiniteSupports.{w} F W)
    {x : F.obj (∐ fun n : ULift.{w} ℕ => W n.down)}
    (hx : F.map (oneSubShift.{w} W t) x = 0) : x = 0 := by
  have h : ∀ (k : ℕ), F.map (proj (fun n : ULift.{w} ℕ => W n.down) ⟨k⟩) x = 0 := fun k => by
    induction k with
    | zero =>
      rw [← oneSubShift_proj_zero W t, F.map_comp, ConcreteCategory.comp_apply, hx, map_zero]
    | succ k ih =>
      have h : F.map (oneSubShift.{w} W t ≫
          proj (fun n : ULift.{w} ℕ => W n.down) ⟨k + 1⟩) x = 0 := by
        rw [F.map_comp, ConcreteCategory.comp_apply, hx, map_zero]
      rw [oneSubShift_proj_succ, F.map_sub] at h
      change F.map _ x - F.map _ x = 0 at h
      rwa [F.map_comp, ConcreteCategory.comp_apply, ih, map_zero, sub_zero] at h
  obtain ⟨s, hs⟩ := hF x
  rw [hs]
  exact Finset.sum_eq_zero fun ⟨k⟩ _ => by
    rw [F.map_comp, ConcreteCategory.comp_apply, h, map_zero]

omit [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- Modulo the image of one minus the shift every element comes from an arbitrarily late stage. -/
theorem HasFiniteSupports.exists_stage (hF : HasFiniteSupports.{w} F W)
    (x : F.obj (∐ fun n : ULift.{w} ℕ => W n.down)) (N₀ : ℕ) :
    ∃ N, N₀ ≤ N ∧ ∃ (y : F.obj (W N)) (z : F.obj (∐ fun n : ULift.{w} ℕ => W n.down)),
      x = F.map (Sigma.ι (fun n : ULift.{w} ℕ => W n.down) ⟨N⟩) y +
        F.map (oneSubShift.{w} W t) z := by
  let ι := fun j => Sigma.ι (fun n : ULift.{w} ℕ => W n.down) j
  have step : ∀ (k m : ℕ) (y : F.obj (W k)), ∃ (y' : F.obj (W (k + m)))
      (z : F.obj (∐ fun n : ULift.{w} ℕ => W n.down)),
      F.map (ι ⟨k⟩) y = F.map (ι ⟨k + m⟩) y' + F.map (oneSubShift.{w} W t) z := by
    intro k m y
    induction m with
    | zero => exact ⟨y, 0, by rw [map_zero, add_zero]; rfl⟩
    | succ m ih =>
      obtain ⟨y', z, h⟩ := ih
      refine ⟨F.map (t (k + m)) y', z + F.map (ι ⟨k + m⟩) y', ?_⟩
      have e : F.map (oneSubShift.{w} W t) (F.map (ι ⟨k + m⟩) y') =
          F.map (ι ⟨k + m⟩) y' - F.map (ι ⟨k + m + 1⟩) (F.map (t (k + m)) y') := by
        rw [← ConcreteCategory.comp_apply, ← F.map_comp, ι_oneSubShift, F.map_sub]
        change F.map _ y' - F.map _ y' = _
        rw [F.map_comp, ConcreteCategory.comp_apply]
      rw [h, map_add, e, ← add_assoc]
      change _ = F.map (ι ⟨k + m + 1⟩) _ + _ + _
      abel
  obtain ⟨s, hs⟩ := hF x
  let N := s.sup ULift.down + N₀
  refine ⟨N, Nat.le_add_left _ _, ?_⟩
  rw [hs]
  suffices h : ∀ r ⊆ s, ∃ (y : F.obj (W N)) (z : F.obj (∐ fun n : ULift.{w} ℕ => W n.down)),
      ∑ j ∈ r, F.map (proj (fun n : ULift.{w} ℕ => W n.down) j ≫ ι j) x =
        F.map (ι ⟨N⟩) y + F.map (oneSubShift.{w} W t) z from h s (Finset.Subset.refl s)
  intro r hr
  classical
  induction r using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp⟩
  | insert j r hj ih =>
    obtain ⟨y, z, h⟩ := ih ((Finset.subset_insert j r).trans hr)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le
      ((Finset.le_sup (f := ULift.down) (hr (Finset.mem_insert_self j r))).trans
        (Nat.le_add_right _ N₀))
    obtain ⟨y', z', h'⟩ := step j.down m (F.map (proj _ j) x)
    change N = _ at hm
    clear_value N
    subst hm
    refine ⟨y' + y, z' + z, ?_⟩
    rw [Finset.sum_insert hj, h, F.map_comp, ConcreteCategory.comp_apply, map_add, map_add]
    exact (congrArg (· + _) h').trans (add_add_add_comm _ _ _ _)

omit [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- Maps out of an object that sees finitely many summands, composed with a functor that keeps
countable coproducts, have finitely supported elements. -/
theorem hasFiniteSupports_coyoneda {D : Type*} [Category.{v'} D] [Preadditive D] (G : C ⥤ D)
    [G.Additive] [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) G] {E : D}
    (hE : CompactThick.factorsFiniteSums.{w} D E) (W : ℕ → C) :
    HasFiniteSupports.{w} (G ⋙ preadditiveCoyoneda.obj (op E)) W := fun x => by
  let Y : ULift.{w} ℕ → C := fun n => W n.down
  let hc := isColimitCofanMkObjOfIsColimit G Y _ (coproductIsCoproduct Y)
  have : HasCoproduct fun j => G.obj (Y j) := ⟨⟨⟨_, hc⟩⟩⟩
  let c : ∐ (fun j => G.obj (Y j)) ⟶ G.obj (∐ Y) := Sigma.desc fun j => G.map (Sigma.ι Y j)
  let c' : G.obj (∐ Y) ⟶ ∐ fun j => G.obj (Y j) :=
    Cofan.IsColimit.desc hc fun j => Sigma.ι (fun j => G.obj (Y j)) j
  have hc' : ∀ j, G.map (Sigma.ι Y j) ≫ c' = Sigma.ι (fun j => G.obj (Y j)) j := fun j =>
    Cofan.IsColimit.fac hc _ j
  have hι : ∀ j, Sigma.ι (fun j => G.obj (Y j)) j ≫ c = G.map (Sigma.ι Y j) := fun j =>
    Sigma.ι_desc _ _
  have hproj : ∀ j, c' ≫ CompactThick.sigmaProj _ j = G.map (proj Y j) := fun j => by
    refine Cofan.IsColimit.hom_ext hc _ _ fun i => ?_
    change G.map (Sigma.ι Y i) ≫ c' ≫ _ = G.map (Sigma.ι Y i) ≫ _
    rw [← Category.assoc, hc', ← G.map_comp]
    by_cases h : i = j
    · subst h
      rw [CompactThick.ι_sigmaProj_self, ι_proj_self, G.map_id]
    · rw [CompactThick.ι_sigmaProj_of_ne _ h, ι_proj_of_ne Y h, G.map_zero]
  have hcc : c' ≫ c = 𝟙 _ := Cofan.IsColimit.hom_ext hc _ _ fun i => by
    change G.map (Sigma.ι Y i) ≫ c' ≫ c = G.map (Sigma.ι Y i) ≫ 𝟙 _
    rw [← Category.assoc, hc', hι, Category.comp_id]
  obtain ⟨f, rfl⟩ : ∃ f : E ⟶ G.obj (∐ Y), f = x := ⟨x, rfl⟩
  obtain ⟨s, hs⟩ := hE (fun j => G.obj (Y j)) (f ≫ c')
  refine ⟨s, ?_⟩
  have h : f = ∑ j ∈ s, f ≫ G.map (proj Y j ≫ Sigma.ι Y j) := by
    calc f = (f ≫ c') ≫ c := by rw [Category.assoc, hcc, Category.comp_id]
      _ = ((f ≫ c') ≫ CompactThick.sigmaRestrict _ s) ≫ c := by rw [hs]
      _ = _ := by
        rw [CompactThick.sigmaRestrict, Preadditive.comp_sum, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [G.map_comp]
        simp only [Category.assoc, hι, reassoc_of% (hproj j)]
  exact h

variable [F.IsHomological] {Z : C} {π : (∐ fun n : ULift.{w} ℕ => W n.down) ⟶ Z}
  {δ : Z ⟶ (∐ fun n : ULift.{w} ℕ => W n.down)⟦(1 : ℤ)⟧}
  (hT : Triangle.mk (oneSubShift.{w} W t) π δ ∈ distTriang C)
  (hsupp : ∀ n : ℤ, HasFiniteSupports.{w} (shiftFunctor C n ⋙ F) W)

include hT hsupp

/-- The map from the coproduct to the cone is surjective in every degree. -/
theorem exists_map_shift_eq (n : ℤ) (z : F.obj (Z⟦n⟧)) : ∃ x, F.map (π⟦n⟧' ) x = z := by
  let := Functor.ShiftSequence.tautological F ℤ
  refine (ShortComplex.ab_exact_iff _).1
    (F.homologySequence_exact₃ _ hT n (n + 1) rfl) z ?_
  refine (hsupp (n + 1)).eq_zero_of_map_oneSubShift (t := t) ?_
  exact congrArg (fun f => f z) (F.homologySequenceδ_comp _ hT n (n + 1) rfl)

/-- **A homological functor that vanishes on all stages vanishes at the cone.** -/
theorem isZero_of_triangle_oneSubShift (n : ℤ) (h : ∀ m, IsZero (F.obj ((W m)⟦n⟧))) :
    IsZero (F.obj (Z⟦n⟧)) := by
  have h₀ : ∀ x : F.obj ((∐ fun m : ULift.{w} ℕ => W m.down)⟦n⟧), x = 0 := fun x => by
    obtain ⟨s, hs⟩ := hsupp n x
    rw [hs]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := AddCommGrpCat.subsingleton_of_isZero (h j.down)
    rw [Functor.map_comp, ConcreteCategory.comp_apply]
    exact (congrArg _ (Subsingleton.elim (α := F.obj ((W j.down)⟦n⟧)) _ 0)).trans (map_zero _)
  have : Subsingleton (F.obj (Z⟦n⟧)) := ⟨fun z z' => ?_⟩
  · exact AddCommGrpCat.isZero_of_subsingleton _
  obtain ⟨x, rfl⟩ := exists_map_shift_eq hT hsupp n z
  obtain ⟨x', rfl⟩ := exists_map_shift_eq hT hsupp n z'
  rw [h₀ x, h₀ x']

variable {a}

/-- The comparison out of the cone is bijective where the sequence is eventually constant. -/
theorem bijective_map_of_eventually_isIso {v : Z ⟶ X}
    (hv : π ≫ v = Sigma.desc fun m : ULift.{w} ℕ => a m.down)
    (n : ℤ) {N : ℕ} (hN : ∀ m, N ≤ m → IsIso (F.map ((a m)⟦n⟧' ))) :
    Function.Bijective (F.map (v⟦n⟧' )) := by
  let ι := fun j => Sigma.ι (fun m : ULift.{w} ℕ => W m.down) j
  have hι : ∀ (m : ℕ) (y : F.obj ((W m)⟦n⟧)),
      F.map (v⟦n⟧' ) (F.map (π⟦n⟧' ) (F.map ((ι ⟨m⟩)⟦n⟧' ) y)) = F.map ((a m)⟦n⟧' ) y :=
    fun m y => by
    simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rw [Category.assoc, hv, Sigma.ι_desc]
  refine ⟨(injective_iff_map_eq_zero (F.map (v⟦n⟧' )).hom).2 fun z hz => ?_, fun x => ?_⟩
  · obtain ⟨x, rfl⟩ := exists_map_shift_eq hT hsupp n z
    obtain ⟨M, hM, y, z', hx⟩ := (hsupp n).exists_stage (t := t) x N
    have h0 : F.map (π⟦n⟧' ) ((shiftFunctor C n ⋙ F).map (oneSubShift.{w} W t) z') = 0 := by
      change F.map (π⟦n⟧' ) (F.map ((oneSubShift.{w} W t)⟦n⟧' ) z') = 0
      rw [← ConcreteCategory.comp_apply, ← F.map_comp, ← Functor.map_comp,
        show oneSubShift.{w} W t ≫ π = 0 from comp_distTriang_mor_zero₁₂ _ hT,
        Functor.map_zero, Functor.map_zero]
      rfl
    subst hx
    rw [map_add, h0, add_zero] at hz ⊢
    change F.map (π⟦n⟧' ) (F.map ((ι ⟨M⟩)⟦n⟧' ) y) = 0
    change F.map (v⟦n⟧' ) (F.map (π⟦n⟧' ) (F.map ((ι ⟨M⟩)⟦n⟧' ) y)) = 0 at hz
    rw [hι] at hz
    have := hN M hM
    rw [(injective_iff_map_eq_zero (F.map ((a M)⟦n⟧' )).hom).1
      ((AddCommGrpCat.mono_iff_injective _).1 inferInstance) y hz, map_zero, map_zero]
  · have := hN N le_rfl
    obtain ⟨y, hy⟩ := (AddCommGrpCat.epi_iff_surjective (F.map ((a N)⟦n⟧' ))).1 inferInstance x
    exact ⟨F.map (π⟦n⟧' ) (F.map ((ι ⟨N⟩)⟦n⟧' ) y), (hι N y).trans hy⟩

omit hT hsupp

/-- **An eventually constant exhausting sequence has `X` as its colimit**: `X` is the cone of one
minus the shift, when homological functors with finitely supported elements detect zero objects
and each makes `a n` invertible in every degree for large `n`. -/
theorem exists_triangle_of_eventually_isIso (ha : ∀ n, t n ≫ a (n + 1) = a n) {I : Type*}
    (G : I → C ⥤ AddCommGrpCat.{v'})
    [∀ i, (G i).IsHomological]
    (hdet : ∀ Y : C, (∀ i (n : ℤ), IsZero ((G i).obj (Y⟦n⟧))) → IsZero Y)
    (hsupp : ∀ i (n : ℤ), HasFiniteSupports.{w} (shiftFunctor C n ⋙ G i) W)
    (hiso : ∀ i (n : ℤ), ∃ N, ∀ m, N ≤ m → IsIso ((G i).map ((a m)⟦n⟧' ))) :
    ∃ δ, Triangle.mk (oneSubShift.{w} W t) (Sigma.desc fun n : ULift.{w} ℕ => a n.down) δ ∈
      distTriang C := by
  obtain ⟨Z, π, δ, hT⟩ := distinguished_cocone_triangle (oneSubShift.{w} W t)
  obtain ⟨v, hv⟩ : ∃ v : Z ⟶ X, Sigma.desc (fun n : ULift.{w} ℕ => a n.down) = π ≫ v :=
    Triangle.yoneda_exact₂ _ hT _ (Sigma.hom_ext _ _ fun ⟨k⟩ => by
      change Sigma.ι (fun n : ULift.{w} ℕ => W n.down) ⟨k⟩ ≫ oneSubShift.{w} W t ≫ _ = _
      rw [← Category.assoc, ι_oneSubShift, Preadditive.sub_comp, Category.assoc, Sigma.ι_desc,
        Sigma.ι_desc, ha, sub_self]
      exact comp_zero.symm)
  have : IsIso v := by
    obtain ⟨Y, g, d, hY⟩ := distinguished_cocone_triangle v
    refine (Triangle.isZero₃_iff_isIso₁ _ hY).1 (hdet Y fun i n => ?_)
    let := Functor.ShiftSequence.tautological (G i) ℤ
    have hb : ∀ m : ℤ, IsIso (((G i).shift m).map v) := fun m => by
      obtain ⟨N, hN⟩ := hiso i m
      exact (ConcreteCategory.isIso_iff_bijective _).2
        (bijective_map_of_eventually_isIso hT (hsupp i) hv.symm m hN)
    have := hb n
    have := hb (n + 1)
    refine ((G i).homologySequence_exact₃ _ hY n (n + 1) rfl).isZero_X₂
      (((G i).homologySequence_epi_shift_map_mor₁_iff _ hY n).1
        (inferInstanceAs (Epi (((G i).shift n).map v))))
      (((G i).homologySequence_mono_shift_map_mor₁_iff _ hY n (n + 1) rfl).1
        (inferInstanceAs (Mono (((G i).shift (n + 1)).map v))))
  refine ⟨inv v ≫ δ, isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (asIso v).symm
      ((Category.comp_id _).trans (Category.id_comp _).symm) ?_ ?_)⟩
  · change Sigma.desc (fun n : ULift.{w} ℕ => a n.down) ≫ inv v = 𝟙 _ ≫ π
    rw [hv, Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
  · change (inv v ≫ δ) ≫ (𝟙 _)⟦(1 : ℤ)⟧' = inv v ≫ δ
    rw [Functor.map_id, Category.comp_id]

end CategoryTheory.Triangulated.CompactLocalizing
