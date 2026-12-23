/-
The cohomology of the coherent sheaves on the Hilbert schemes of the plane is finitely generated.
-/
import Canon.Lemmas.ClassicalLanglands.Coherent.GradedCech.ChartSystem
import Canon.Lemmas.Supplements.CechFamilies
import Canon.Lemmas.FurtherNotions.HilbertAction.EulerCharacteristic.Cohomology
import Canon.Lemmas.FurtherNotions.HilbertAction.SectionModules

/-!
# The cohomology is finitely generated

The Hilbert scheme of `n` points of the plane is projective over the symmetric product.  The ratios
of the frames are the ratios of the coordinates of an embedding.  So the cohomology of a coherent
sheaf is finitely generated over the functions that come from the symmetric product.

## Main results

* `Supplements.HilbertKTheory.IsCoherent.isFinite_cohomology`: the cohomology of a coherent sheaf
  is finitely generated.
-/

noncomputable section

open CategoryTheory Limits

namespace Supplements.HilbertKTheory

open Functions Site GradedModule Degree

attribute [local instance] frameOrder

variable {n : ℕ} {F : Site {n} ⥤ ModuleCat.{0} ℂ} (hF : IsQuasiCoherent F)
  {S T U : Finset (Frame n)}

/-- The maps of the sections over an intersection. -/
theorem frameSystem_map_apply {v w : Degree (basePiece n)} (f : v ⟶ w)
    (x : ((frameSystem F).obj S).obj v) (hS : PLift S.Nonempty) :
    ((frameSystem F).obj S).map f x hS =
      F.map (frameHom hS.down hS.down (subset_refl S) f) (x hS) := by
  show (if hT : S.Nonempty then (F.map (frameHom hT hS.down _ f)).hom ∘ₗ LinearMap.proj ⟨hT⟩
    else 0) x = _
  rw [dif_pos hS.down]
  rfl

/-- The restriction to the intersection with further open sets. -/
theorem frameSystem_trans_apply (h : S ⊆ T) (hS : S.Nonempty) {v : Degree (basePiece n)}
    (x : ((frameSystem F).obj S).obj v) (hT : PLift T.Nonempty) :
    ((frameSystem F).map (homOfLE h)).app v x hT =
      F.map (frameHom hS hT.down h (𝟙 v)) (x ⟨hS⟩) := by
  show (if hS : S.Nonempty then (F.map (frameHom hS hT.down _ (𝟙 v))).hom ∘ₗ LinearMap.proj ⟨hS⟩
    else 0) x = _
  rw [dif_pos hS]
  rfl

variable (S) in
/-- The sections of all degrees over the intersection of the open sets of the frames in `S`. -/
def FrameSections : Type := ∀ hS : PLift S.Nonempty, Sections hF (frameSite S hS.down 0)

namespace FrameSections

instance : AddCommGroup (FrameSections hF S) :=
  inferInstanceAs (AddCommGroup (∀ hS : PLift S.Nonempty, Sections hF (frameSite S hS.down 0)))

instance (hS : S.Nonempty) :
    Module (Functions (S.image Subtype.val)) (Sections hF (frameSite S hS 0)) :=
  Sections.instModuleFunctions (A := frameSite S hS 0) hF

instance : Module (Functions (S.image Subtype.val)) (FrameSections hF S) :=
  inferInstanceAs (Module _ (∀ hS : PLift S.Nonempty, Sections hF (frameSite S hS.down 0)))

instance : Module (BaseRing n) (FrameSections hF S) :=
  Module.compHom _ (baseHom (S.image Subtype.val)).toRingHom

variable {hF}

theorem base_smul (f : BaseRing n) (x : FrameSections hF S) :
    f • x = (baseHom (S.image Subtype.val) f : Functions (S.image Subtype.val)) • x := rfl

instance : SMulCommClass (Functions (S.image Subtype.val)) (BaseRing n) (FrameSections hF S) :=
  ⟨fun f b x => by rw [base_smul, base_smul, smul_comm]⟩

theorem smul_apply (f : Functions (S.image Subtype.val)) (x : FrameSections hF S)
    (hS : PLift S.Nonempty) :
    (f • x) hS = (f : Functions (frameSite S hS.down 0).chart) • x hS := rfl

theorem base_smul_apply (f : BaseRing n) (x : FrameSections hF S) (hS : PLift S.Nonempty) :
    (f • x) hS = (baseHom _ f : Functions (frameSite S hS.down 0).chart) • x hS := rfl

variable (hF) in
open scoped Classical in
/-- The restriction to the intersection with further open sets. -/
def restrict (h : S ⊆ T) : FrameSections hF S →ₗ[BaseRing n] FrameSections hF T where
  toFun x hT := if hS : S.Nonempty then
    Sections.map hF (frameHom hS hT.down h (𝟙 ⟨0⟩)) (x ⟨hS⟩) else 0
  map_add' x y := funext fun hT => by
    by_cases hS : S.Nonempty
    · simp only [dif_pos hS]
      exact map_add _ _ _
    · simp only [dif_neg hS]
      exact (add_zero _).symm
  map_smul' f x := funext fun hT => by
    by_cases hS : S.Nonempty
    · simp only [dif_pos hS, base_smul_apply]
      rw [Sections.map_smul, res_baseHom _ (image_card_frames hS) (image_card_frames hT.down)]
      rfl
    · simp only [dif_neg hS]
      exact (smul_zero (baseHom _ f : Functions (frameSite T hT.down 0).chart)).symm

theorem restrict_apply (h : S ⊆ T) (hS : S.Nonempty) (hT : PLift T.Nonempty)
    (x : FrameSections hF S) :
    restrict hF h x hT = Sections.map hF (frameHom hS hT.down h (𝟙 ⟨0⟩)) (x ⟨hS⟩) :=
  dif_pos hS

theorem eq_zero (hS : ¬ S.Nonempty) (x : FrameSections hF S) : x = 0 :=
  funext fun h => (hS h.down).elim

theorem restrict_self (x : FrameSections hF S) : restrict hF (subset_refl S) x = x :=
  funext fun hS => by
    rw [restrict_apply _ hS.down hS, frameHom_id, Sections.map_id]

theorem restrict_restrict (h : S ⊆ T) (h' : T ⊆ U) (x : FrameSections hF S) :
    restrict hF h' (restrict hF h x) = restrict hF (h.trans h') x := by
  by_cases hS : S.Nonempty
  · have hT := hS.mono h
    refine funext fun hU => ?_
    rw [restrict_apply _ hT, restrict_apply _ hS, restrict_apply _ hS, Sections.map_comp,
      ← frameHom_comp, Category.comp_id]
  · rw [eq_zero hS x, map_zero, map_zero, map_zero]

variable (hF) in
/-- The system of the sections over the intersections. -/
def system : Finset (Frame n) ⥤ ModuleCat.{0} (BaseRing n) where
  obj S := ModuleCat.of _ (FrameSections hF S)
  map f := ModuleCat.ofHom (restrict hF (leOfHom f))
  map_id _ := ModuleCat.hom_ext <| LinearMap.ext restrict_self
  map_comp f g := ModuleCat.hom_ext <| LinearMap.ext fun x =>
    (restrict_restrict (leOfHom f) (leOfHom g) x).symm

theorem restrict_smul (h : S ⊆ T) (f : Functions (S.image Subtype.val))
    (x : FrameSections hF S) :
    restrict hF h (f • x) = res (Finset.image_subset_image h) f • restrict hF h x := by
  by_cases hS : S.Nonempty
  · refine funext fun hT => ?_
    rw [restrict_apply _ hS, smul_apply, smul_apply, restrict_apply _ hS, Sections.map_smul]
  · rw [eq_zero hS x, eq_zero hS (f • _), map_zero, smul_zero]

/-- A section over an intersection. -/
def single {hS : S.Nonempty} (x : Sections hF (frameSite S hS 0)) : FrameSections hF S :=
  fun _ => x

variable {j : Frame n}

theorem mem_chart (hj : j ∈ S) : j.1 ∈ S.image Subtype.val :=
  Finset.mem_image_of_mem _ hj

/-- The denominators of the sections over an intersection. -/
theorem exists_dvd_prod_ratio (hj : j ∈ S)
    (u : Functions (({j} : Finset (Frame n)).image Subtype.val))
    (hu : IsUnit (res (Finset.image_subset_image (Finset.singleton_subset_iff.2 hj)) u :
      Functions (S.image Subtype.val))) : ∃ r : ℕ, u ∣ (∏ l ∈ S, ratio _ j l) ^ r :=
  exists_dvd_pow _ (mem_chart (Finset.mem_singleton_self j)) Finset.subset_union_left hu

/-- The functions that preserve a submodule over the base. -/
def stabiliser (p : Submodule (BaseRing n) (FrameSections hF S)) :
    Subalgebra ℂ (Functions (S.image Subtype.val)) where
  carrier := {f | ∀ z ∈ p, f • z ∈ p}
  mul_mem' {f g} hf hg z hz := by
    rw [mul_smul]
    exact hf _ (hg z hz)
  add_mem' {f g} hf hg z hz := by
    rw [add_smul]
    exact add_mem (hf z hz) (hg z hz)
  algebraMap_mem' c z hz := by
    have h := p.smul_mem (algebraMap ℂ _ c) hz
    rwa [base_smul, AlgHom.commutes] at h

theorem res_prod_ratio (hj : j ∈ S) :
    res (Finset.image_subset_image (Finset.singleton_subset_iff.2 hj))
      (∏ l ∈ S, ratio (({j} : Finset (Frame n)).image Subtype.val) j l) =
        ∏ l ∈ S, ratio (S.image Subtype.val) j l := by
  rw [map_prod]
  exact Finset.prod_congr rfl fun l _ => res_ratio _ (mem_chart (Finset.mem_singleton_self j)) l

theorem exists_restrict_eq (hj : j ∈ S) (x : FrameSections hF S) :
    ∃ (r : ℕ) (y : FrameSections hF {j}), restrict hF (Finset.singleton_subset_iff.2 hj) y =
      (∏ l ∈ S, ratio (S.image Subtype.val) j l) ^ r • x := by
  have hS : S.Nonempty := ⟨j, hj⟩
  obtain ⟨r, y, hy⟩ := Sections.exists_map_eq (ρ := frameHom (Finset.singleton_nonempty j) hS
    (Finset.singleton_subset_iff.2 hj) (𝟙 ⟨0⟩)) (map_one _) (exists_dvd_prod_ratio hj) (x ⟨hS⟩)
  refine ⟨r, single y, funext fun hS' => ?_⟩
  rw [restrict_apply _ (Finset.singleton_nonempty j), smul_apply, ← res_prod_ratio hj]
  exact hy

theorem exists_smul_eq_zero (hj : j ∈ S) {y : FrameSections hF {j}}
    (hy : restrict hF (Finset.singleton_subset_iff.2 hj) y = 0) :
    ∃ r : ℕ, (∏ l ∈ S, ratio (({j} : Finset (Frame n)).image Subtype.val) j l) ^ r • y = 0 := by
  have hS : S.Nonempty := ⟨j, hj⟩
  obtain ⟨r, hr⟩ := Sections.exists_smul_eq_zero (ρ := frameHom (Finset.singleton_nonempty j) hS
    (Finset.singleton_subset_iff.2 hj) (𝟙 ⟨0⟩)) (map_one _) (exists_dvd_prod_ratio hj)
    (x := y ⟨Finset.singleton_nonempty j⟩) (by
      rw [← restrict_apply _ _ ⟨hS⟩, hy]
      rfl)
  exact ⟨r, funext fun hS' => hr⟩

theorem exists_generators (hF : IsCoherent F) (j : Frame n) :
    ∃ (m : ℕ) (y : Fin m → FrameSections hF.isQuasiCoherent {j}),
      ∀ p : Submodule (BaseRing n) (FrameSections hF.isQuasiCoherent {j}), (∀ i, y i ∈ p) →
        (∀ k, ∀ z ∈ p, ratio (({j} : Finset (Frame n)).image Subtype.val) j k • z ∈ p) →
          p = ⊤ := by
  obtain ⟨m, x, hx⟩ := Sections.exists_generators (hF := hF.isQuasiCoherent) hF
    (frameSite {j} (Finset.singleton_nonempty j) 0)
  refine ⟨m, fun i => single (x i), fun p hp hk => ?_⟩
  have hT : stabiliser p = ⊤ := by
    refine eq_top_of_baseHom_mem (mem_chart (Finset.mem_singleton_self j))
      (image_card_frames (Finset.singleton_nonempty j)) (fun B hB => by simpa using hB)
      (fun f z hz => ?_) hk
    exact p.smul_mem f hz
  let p' : Submodule (Functions (frameSite {j} (Finset.singleton_nonempty j) 0).chart)
      (Sections hF.isQuasiCoherent (frameSite {j} (Finset.singleton_nonempty j) 0)) :=
    { carrier := {x | single x ∈ p}
      zero_mem' := p.zero_mem
      add_mem' := p.add_mem
      smul_mem' := fun f x hx => (hT ▸ Algebra.mem_top : f ∈ stabiliser p) _ hx }
  have hp' : p' = ⊤ := by
    rw [eq_top_iff, ← hx]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact hp i
  exact eq_top_iff.2 fun z _ =>
    (hp' ▸ Submodule.mem_top : z ⟨Finset.singleton_nonempty j⟩ ∈ p')

/-- The ratios of the frames on the sections over the intersections. -/
def chartRatios (hF : IsCoherent F) : GradedCech.ChartRatios (system hF.isQuasiCoherent) where
  ring S := Functions (S.image Subtype.val)
  commRing S := inferInstance
  module S := inferInstanceAs (Module _ (FrameSections hF.isQuasiCoherent S))
  smulCommClass S := inferInstanceAs (SMulCommClass (Functions (S.image Subtype.val))
    (BaseRing n) (FrameSections hF.isQuasiCoherent S))
  ratio S j k := ratio _ j k
  ratio_self hj := HilbertKTheory.ratio_self (mem_chart hj)
  ratio_mul k hj hl := HilbertKTheory.ratio_mul (mem_chart hj) (mem_chart hl) k
  res_smul {S T} h j hj k x := by
    refine (restrict_smul h (ratio _ j k) x).trans ?_
    rw [res_ratio _ (mem_chart hj)]
    rfl
  exists_res_eq hj x := exists_restrict_eq hj x
  exists_smul_eq_zero hj _ hy := exists_smul_eq_zero hj hy
  exists_generators := exists_generators hF

/-- The degree `v`. -/
abbrev at' (v : ℤ × ℤ) : Degree (basePiece n) := (up v).obj ⟨0⟩

variable (hF) in
/-- The part of one degree of the sections over an intersection. -/
def part (v : ℤ × ℤ) (S : Finset (Frame n)) :
    (system hF).obj S →+ ((frameSystem F).obj S).obj (at' v) where
  toFun x hS := Sections.proj v (x hS)
  map_zero' := funext fun hS => map_zero (Sections.proj (hF := hF) (A := frameSite S hS.down 0) v)
  map_add' _ _ := funext fun hS =>
    map_add (Sections.proj (hF := hF) (A := frameSite S hS.down 0) v) _ _

theorem part_apply (v : ℤ × ℤ) (x : FrameSections hF S) (hS : PLift S.Nonempty) :
    part hF v S x hS = Sections.proj v (x hS) := rfl

theorem part_trans (v : ℤ × ℤ) (h : S ⊆ T) (hS : S.Nonempty) (x : (system hF).obj S) :
    part hF v T (FinsetComplex.trans (system hF) h x) =
      (FinsetComplex.trans (frameSystem F) h).app (at' v) (part hF v S x) := funext fun hT => by
  refine Eq.trans ?_ (frameSystem_trans_apply h hS _ hT).symm
  refine (congrArg (Sections.proj v) (restrict_apply h hS hT x)).trans ?_
  refine (Sections.proj_map _ v _).trans (map_congr ?_ _)
  exact (map_one (baseHom _)).trans (map_one (baseHom _)).symm

/-- The parts of a product with a function on the base. -/
theorem exists_part_smul (x : FrameSections hF S) : ∃ t : Finset (ℤ × ℤ), ∀ t', t ⊆ t' →
    ∀ (f : BaseRing n) (v : ℤ × ℤ), part hF v S (f • x : FrameSections hF S) =
      ∑ w ∈ t', ((frameSystem F).obj S).map (IsFinite.part f (at' w) (at' v)) (part hF w S x) := by
  by_cases hS : S.Nonempty
  · obtain ⟨t, ht⟩ := Sections.exists_proj_eq_zero (x ⟨hS⟩)
    refine ⟨t, fun t' h f v => funext fun hS => ?_⟩
    let ψ : ((frameSystem F).obj S).obj (at' v) →+ F.obj (frameSite S hS.down (0 + v)) :=
      ⟨⟨fun x => x hS, rfl⟩, fun _ _ => rfl⟩
    refine Eq.trans ?_ (map_sum ψ _ t').symm
    rw [part_apply, base_smul_apply, ← Sections.sum_of_proj fun w hw => ht w fun hw' => hw (h hw'),
      Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Sections.proj_smul_of]
    show _ = ((frameSystem F).obj S).map (IsFinite.part f (at' w) (at' v)) (part hF w S x) hS
    rw [frameSystem_map_apply (IsFinite.part f (at' w) (at' v))]
    refine map_congr ?_ _
    have h1 := DirectSum.coe_decompose_map (f := baseHom (S.image Subtype.val)) (basePiece n)
      (piece (S.image Subtype.val)) Function.injective_id
      (fun _ _ => baseHom_mem_piece (image_card_frames hS.down)) f (rfl : id (v - w) = v - w)
    rw [component_fn]
    refine h1.trans ?_
    show _ = baseHom _ (DirectSum.decompose (basePiece n) f (0 + v - (0 + w)) : BaseRing n)
    rw [add_sub_add_left_eq_sub]
  · exact ⟨∅, fun t' _ f v => funext fun hS' => (hS hS'.down).elim⟩

variable (hF) in
/-- The sections of one degree among those of all degrees. -/
def ofPart (v : ℤ × ℤ) (S : Finset (Frame n)) :
    ((frameSystem F).obj S).obj (at' v) →+ (system hF).obj S where
  toFun x hS := Sections.of hF (frameSite S hS.down 0) v (x hS)
  map_zero' := funext fun hS => map_zero (Sections.of hF (frameSite S hS.down 0) v)
  map_add' _ _ := funext fun hS => map_add (Sections.of hF (frameSite S hS.down 0) v) _ _

theorem part_ofPart (v : ℤ × ℤ) (x : ((frameSystem F).obj S).obj (at' v)) :
    part hF v S (ofPart hF v S x) = x := funext fun hS =>
  Sections.proj_of (hF := hF) (A := frameSite S hS.down 0) v (x hS)

theorem ofPart_trans (v : ℤ × ℤ) (h : S ⊆ T) (hS : S.Nonempty)
    (x : ((frameSystem F).obj S).obj (at' v)) :
    ofPart hF v T ((FinsetComplex.trans (frameSystem F) h).app (at' v) x) =
      FinsetComplex.trans (system hF) h (ofPart hF v S x) := funext fun hT => by
  refine Eq.trans ?_ (restrict_apply h hS hT (ofPart hF v S x)).symm
  refine (congrArg (Sections.of hF _ v) (frameSystem_trans_apply h hS x hT)).trans ?_
  refine Eq.trans ?_ (Sections.map_of (hF := hF)
    (frameHom hS hT.down h (𝟙 (⟨0⟩ : Degree (basePiece n)))) v (x ⟨hS⟩)).symm
  refine congrArg (Sections.of hF _ v) (map_congr ?_ _)
  exact (map_one (baseHom _)).trans (map_one (baseHom _)).symm

end FrameSections

open FrameSections

variable {hF} in
/-- The parts of the products of a cochain with functions on the base. -/
theorem FrameSections.exists_part_smul' {i : ℕ} (c : ↑(FinsetComplex.obj (system hF) i)) :
    ∃ t : Finset (ℤ × ℤ), ∀ (f : BaseRing n) (v : ℤ × ℤ),
      CechFamilies.part (part hF v) (f • c) = ∑ w ∈ t, (FinsetComplex.obj (frameSystem F) i).map
        (IsFinite.part f (at' w) (at' v)) (CechFamilies.part (part hF w) c) := by
  choose t ht using fun S => exists_part_smul (FinsetComplex.proj (system hF) i S c)
  refine ⟨Finset.univ.biUnion t, fun f v => CechFamilies.ext fun S _ => ?_⟩
  rw [CechFamilies.proj_part, map_sum]
  refine Eq.trans ?_ ((ht S _ (Finset.subset_biUnion_of_mem t (Finset.mem_univ S)) f v).trans ?_)
  · exact congrArg _ (map_smul _ f c)
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [GradedModule.app_map, CechFamilies.proj_part]

/-- **The cohomology of a coherent sheaf is finitely generated.** -/
theorem exists_generators_cohomology (hF : IsCoherent F) (i : ℕ) :
    ∃ (κ : Type) (_ : Fintype κ) (w : κ → ℤ × ℤ) (x : ∀ a, (cohomology i F).obj (at' (w a))),
      ∀ (v : ℤ × ℤ) (y : (cohomology i F).obj (at' v)),
        ∃ f : ∀ a, at' (w a) ⟶ at' v, y = ∑ a, (cohomology i F).map (f a) (x a) := by
  obtain ⟨s, c, hc, hgen⟩ := OblomkovRozansky.exists_generators_of_finite_homology
    ((FinsetComplex.complex (system hF.isQuasiCoherent)).sc i)
    ((chartRatios hF).finite_homology i)
  let P (v : ℤ × ℤ) {j : ℕ} (c : (FinsetComplex.complex (system hF.isQuasiCoherent)).X j) :
      ((FinsetComplex.complex (frameSystem F)).X j).obj (at' v) :=
    CechFamilies.part (part hF.isQuasiCoherent v) c
  have hP : ∀ v j k c, P v ((FinsetComplex.complex (system hF.isQuasiCoherent)).d j k c) =
      ((FinsetComplex.complex (frameSystem F)).d j k).app (at' v) (P v c) := fun v j k =>
    CechFamilies.part_complex_d (part_trans v) j k
  choose t ht using fun a => exists_part_smul' (c a)
  have hg : ∀ a w, ((FinsetComplex.complex (frameSystem F)).sc i).g.app (at' w) (P w (c a)) = 0 :=
    fun a w => (hP w i _ (c a)).symm.trans
      ((congrArg (P w) (hc a)).trans (CechFamilies.part_zero _))
  choose y hy using fun a w => exists_hasClass_of_eq_zero (hg a w)
  refine ⟨(a : Fin s) × t a, inferInstance, fun p => p.2, fun p => y p.1 p.2, fun v z => ?_⟩
  obtain ⟨x, hx⟩ := exists_hasClass z
  have hx0 : (FinsetComplex.d (frameSystem F) i).app (at' v) x = 0 := by
    have h1 : ∀ j, i + 1 = j → ((FinsetComplex.complex (frameSystem F)).d i j).app (at' v) x = 0 →
        (FinsetComplex.d (frameSystem F) i).app (at' v) x = 0 := by
      rintro _ rfl h
      rwa [FinsetComplex.complex_d] at h
    exact h1 _ (CochainComplex.next ℕ i).symm hx.g_eq_zero
  obtain ⟨c₀, hc₀, hx₀⟩ := CechFamilies.exists_cocycle (G := system hF.isQuasiCoherent)
    (ofPart_trans v) hx0
  obtain ⟨b, η, hη⟩ := hgen c₀ (hc₀ _)
  have hx1 : P v c₀ = x := CechFamilies.ext fun S hS =>
    (CechFamilies.proj_part _ _ _).trans ((congrArg _ (hx₀ S hS)).trans (part_ofPart v _))
  refine ⟨fun p => IsFinite.part (b p.1) (at' p.2) (at' v), ?_⟩
  have h2 := HasClass.sum (s := Finset.univ) fun (p : (a : Fin s) × t a) _ =>
    (hy p.1 p.2).map (IsFinite.part (b p.1) (at' p.2) (at' v))
  refine sub_eq_zero.1 ((hx.sub h2).eq_zero_iff.2 ⟨P v η, ?_⟩)
  have h3 : P v (∑ a, b a • c a) = ∑ p : (a : Fin s) × t a,
      ((FinsetComplex.complex (frameSystem F)).X i).map (IsFinite.part (b p.1) (at' p.2) (at' v))
        (P p.2 (c p.1)) := by
    rw [Fintype.sum_sigma]
    refine (CechFamilies.part_sum _ _ _).trans (Finset.sum_congr rfl fun a _ => ?_)
    exact (ht a (b a) v).trans (Finset.sum_coe_sort (t a) fun w =>
      ((FinsetComplex.complex (frameSystem F)).X i).map (IsFinite.part (b a) (at' w) (at' v))
        (P w (c a))).symm
  have h4 := (hx1.symm.trans (congrArg (P v) hη)).trans (CechFamilies.part_add _ _ _)
  exact (hP v _ i η).symm.trans (eq_sub_of_add_eq' (h4.trans (congrArg (· + _) h3)).symm)

/-- The maps of the cochains are linear in the functions on the base. -/
theorem IsQuasiCoherent.frameComplex_linear (hF : IsQuasiCoherent F) (i : ℕ)
    {v w : Degree (basePiece n)} (c : ℂ) (f g h : v ⟶ w) (hfg : elt h = c • elt f + elt g)
    (x : ((FinsetComplex.complex (frameSystem F)).X i).obj v) :
    ((FinsetComplex.complex (frameSystem F)).X i).map h x =
      c • ((FinsetComplex.complex (frameSystem F)).X i).map f x +
        ((FinsetComplex.complex (frameSystem F)).X i).map g x := by
  refine CechFamilies.ext (H := frameSystem F) (i := i) fun S _ => ?_
  let p := FinsetComplex.proj (frameSystem F) i S
  have h1 (f : v ⟶ w) := GradedModule.app_map p f x
  refine (h1 h).trans (Eq.trans ?_ ((map_add (p.app w).hom _ _).trans
    (congrArg₂ (· + ·) ((map_smul (p.app w).hom c _).trans (congrArg (c • ·) (h1 f))) (h1 g))).symm)
  refine funext fun hS => ?_
  show ((frameSystem F).obj S).map h _ hS =
    c • ((frameSystem F).obj S).map f _ hS + ((frameSystem F).obj S).map g _ hS
  rw [frameSystem_map_apply, frameSystem_map_apply, frameSystem_map_apply,
    hF.linear c (frameHom hS.down hS.down (subset_refl S) f)
      (frameHom hS.down hS.down (subset_refl S) g)]
  · rfl
  · show baseHom _ (elt h) = c • baseHom _ (elt f) + baseHom _ (elt g)
    rw [hfg, map_add, map_smul]

/-- **The cohomology of a coherent sheaf is finitely generated.** -/
theorem IsCoherent.isFinite_cohomology (hF : IsCoherent F) (i : ℕ) : IsFinite (cohomology i F) where
  linear {v w} c f g h hfg y := by
    obtain ⟨x, hx⟩ := exists_hasClass y
    have h1 := hF.isQuasiCoherent.frameComplex_linear i c f g h hfg x
    have h2 := (hx.map h).sub (((hx.map f).smul c).add (hx.map g))
    have h3 := h2.eq_zero_iff.2 ⟨0, (map_zero _).trans (sub_eq_zero.2 h1).symm⟩
    exact sub_eq_zero.1 h3
  finite := by
    obtain ⟨κ, _, w, x, hx⟩ := exists_generators_cohomology hF i
    let e := Fintype.equivFin κ
    refine ⟨_, fun a => at' (w (e.symm a)), fun a => x (e.symm a), fun v y => ?_⟩
    obtain ⟨u, rfl⟩ : ∃ u, v = at' u := ⟨v.val, Degree.ext (zero_add _).symm⟩
    obtain ⟨f, rfl⟩ := hx u y
    exact ⟨fun a => f (e.symm a), (Equiv.sum_comp e.symm _).symm⟩

end Supplements.HilbertKTheory

end
