/-
The higher direct images from the nested Hilbert schemes of the plane are coherent.
-/
import Canon.Lemmas.ClassicalLanglands.Coherent.GradedCech.ChartSystem
import Canon.Lemmas.Supplements.CechFamilies
import Canon.Lemmas.FurtherNotions.HilbertAction.DirectImageLocal
import Canon.Lemmas.FurtherNotions.HilbertAction.FrameRatios
import Canon.Lemmas.FurtherNotions.HilbertAction.SectionModules

/-!
# Direct images are coherent

The sections of all degrees of a coherent sheaf over the charts of the frames have the ratios of the
frames as chart ratios.  So their Čech cohomology is finitely generated over the functions on the
base, and the higher direct images are coherent.

## Main results

* `Supplements.HilbertKTheory.IsCoherent.directImage`: the higher direct images of a coherent
  sheaf are coherent.
-/

noncomputable section

open CategoryTheory Limits

namespace Supplements.HilbertKTheory

open Functions Site

attribute [local instance] frameOrder

variable {n : ℕ} {F : Site {n, n + 1} ⥤ ModuleCat.{0} ℂ} (hF : IsQuasiCoherent F)
  (A : Site {n + 1}) {S T U : Finset (Frame n)}

/-- The sections of all degrees over the intersection of the charts of the frames in `S`. -/
def FibreSections (S : Finset (Frame n)) : Type :=
  ∀ hS : PLift S.Nonempty, Sections hF (fibreSite S hS.down A)

namespace FibreSections

instance : AddCommGroup (FibreSections hF A S) :=
  inferInstanceAs (AddCommGroup (∀ hS : PLift S.Nonempty, Sections hF (fibreSite S hS.down A)))

instance (hS : S.Nonempty) :
    Module (Functions (S.image Subtype.val ∪ A.chart)) (Sections hF (fibreSite S hS A)) :=
  Sections.instModuleFunctions (A := fibreSite S hS A) hF

instance : Module (Functions (S.image Subtype.val ∪ A.chart)) (FibreSections hF A S) :=
  inferInstanceAs (Module _ (∀ hS : PLift S.Nonempty, Sections hF (fibreSite S hS.down A)))

instance : Module (Functions A.chart) (FibreSections hF A S) :=
  Module.compHom _ (res Finset.subset_union_right :
    Functions A.chart →ₐ[ℂ] Functions (S.image Subtype.val ∪ A.chart)).toRingHom

variable {hF A}

theorem base_smul (f : Functions A.chart) (x : FibreSections hF A S) :
    f • x = (res Finset.subset_union_right f : Functions (S.image Subtype.val ∪ A.chart)) • x := rfl

instance : SMulCommClass (Functions (S.image Subtype.val ∪ A.chart)) (Functions A.chart)
    (FibreSections hF A S) :=
  ⟨fun f b x => by rw [base_smul, base_smul, smul_comm]⟩

theorem base_smul_apply (f : Functions A.chart) (x : FibreSections hF A S)
    (hS : PLift S.Nonempty) : (f • x) hS =
      (res Finset.subset_union_right f : Functions (fibreSite S hS.down A).chart) • x hS := rfl

theorem smul_apply (f : Functions (S.image Subtype.val ∪ A.chart)) (x : FibreSections hF A S)
    (hS : PLift S.Nonempty) : (f • x) hS =
      (f : Functions (fibreSite S hS.down A).chart) • x hS := rfl

variable (hF A) in
open scoped Classical in
/-- The restriction to the intersection with further charts. -/
def restrict (h : S ⊆ T) : FibreSections hF A S →ₗ[Functions A.chart] FibreSections hF A T where
  toFun x hT := if hS : S.Nonempty then
    Sections.map hF (fibreHom hS hT.down h (𝟙 A)) (x ⟨hS⟩) else 0
  map_add' x y := funext fun hT => by
    by_cases hS : S.Nonempty
    · simp only [dif_pos hS]
      exact map_add _ _ _
    · simp only [dif_neg hS]
      exact (add_zero _).symm
  map_smul' f x := funext fun hT => by
    by_cases hS : S.Nonempty
    · simp only [dif_pos hS, base_smul_apply]
      rw [Sections.map_smul, res_res]
      rfl
    · simp only [dif_neg hS]
      exact (smul_zero
        (res Finset.subset_union_right f : Functions (fibreSite T hT.down A).chart)).symm

theorem restrict_apply (h : S ⊆ T) (hS : S.Nonempty) (hT : PLift T.Nonempty)
    (x : FibreSections hF A S) :
    restrict hF A h x hT = Sections.map hF (fibreHom hS hT.down h (𝟙 A)) (x ⟨hS⟩) :=
  dif_pos hS

theorem eq_zero (hS : ¬ S.Nonempty) (x : FibreSections hF A S) : x = 0 :=
  funext fun h => (hS h.down).elim

theorem restrict_self (x : FibreSections hF A S) : restrict hF A (subset_refl S) x = x :=
  funext fun hS => by
    rw [restrict_apply _ hS.down hS, fibreHom_id, Sections.map_id]

theorem restrict_restrict (h : S ⊆ T) (h' : T ⊆ U) (x : FibreSections hF A S) :
    restrict hF A h' (restrict hF A h x) = restrict hF A (h.trans h') x := by
  by_cases hS : S.Nonempty
  · have hT := hS.mono h
    refine funext fun hU => ?_
    rw [restrict_apply _ hT, restrict_apply _ hS, restrict_apply _ hS, Sections.map_comp,
      ← fibreHom_comp, Category.comp_id]
  · rw [eq_zero hS x, map_zero, map_zero, map_zero]

variable (hF A) in
/-- The system of the sections over the intersections. -/
def system : Finset (Frame n) ⥤ ModuleCat.{0} (Functions A.chart) where
  obj S := ModuleCat.of _ (FibreSections hF A S)
  map f := ModuleCat.ofHom (restrict hF A (leOfHom f))
  map_id _ := ModuleCat.hom_ext <| LinearMap.ext restrict_self
  map_comp f g := ModuleCat.hom_ext <| LinearMap.ext fun x =>
    (restrict_restrict (leOfHom f) (leOfHom g) x).symm

theorem restrict_smul (h : S ⊆ T) (f : Functions (S.image Subtype.val ∪ A.chart))
    (x : FibreSections hF A S) : restrict hF A h (f • x) =
      res (Finset.union_subset_union_left (Finset.image_subset_image h)) f • restrict hF A h x := by
  by_cases hS : S.Nonempty
  · refine funext fun hT => ?_
    rw [restrict_apply _ hS, smul_apply, smul_apply, restrict_apply _ hS, Sections.map_smul]
  · rw [eq_zero hS x, eq_zero hS (f • _), map_zero, smul_zero]

/-- A section over an intersection. -/
def single {hS : S.Nonempty} (x : Sections hF (fibreSite S hS A)) : FibreSections hF A S :=
  fun _ => x

variable {j : Frame n}

theorem mem_chart (hj : j ∈ S) : j.1 ∈ S.image Subtype.val ∪ A.chart :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj)

/-- The denominators of the sections over an intersection. -/
theorem exists_dvd_prod_ratio (hj : j ∈ S)
    (u : Functions (({j} : Finset (Frame n)).image Subtype.val ∪ A.chart))
    (hu : IsUnit (res (Finset.union_subset_union_left (Finset.image_subset_image
      (Finset.singleton_subset_iff.2 hj))) u : Functions (S.image Subtype.val ∪ A.chart))) :
    ∃ r : ℕ, u ∣ (∏ l ∈ S, ratio _ j l) ^ r :=
  exists_dvd_pow _ (mem_chart (Finset.mem_singleton_self j))
    (Finset.union_subset_union_right Finset.subset_union_right) hu

/-- The functions that preserve a submodule over the base. -/
def stabiliser (p : Submodule (Functions A.chart) (FibreSections hF A S)) :
    Subalgebra ℂ (Functions (S.image Subtype.val ∪ A.chart)) where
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
    res (Finset.union_subset_union_left
        (Finset.image_subset_image (Finset.singleton_subset_iff.2 hj)))
      (∏ l ∈ S, ratio (({j} : Finset (Frame n)).image Subtype.val ∪ A.chart) j l) =
        ∏ l ∈ S, ratio (S.image Subtype.val ∪ A.chart) j l := by
  rw [map_prod]
  exact Finset.prod_congr rfl fun l _ => res_ratio _ (mem_chart (Finset.mem_singleton_self j)) l

theorem exists_restrict_eq (hj : j ∈ S) (x : FibreSections hF A S) :
    ∃ (r : ℕ) (y : FibreSections hF A {j}), restrict hF A (Finset.singleton_subset_iff.2 hj) y =
      (∏ l ∈ S, ratio (S.image Subtype.val ∪ A.chart) j l) ^ r • x := by
  have hS : S.Nonempty := ⟨j, hj⟩
  obtain ⟨r, y, hy⟩ := Sections.exists_map_eq (ρ := fibreHom (Finset.singleton_nonempty j) hS
    (Finset.singleton_subset_iff.2 hj) (𝟙 A)) (map_one _) (exists_dvd_prod_ratio hj) (x ⟨hS⟩)
  refine ⟨r, single y, funext fun hS' => ?_⟩
  rw [restrict_apply _ (Finset.singleton_nonempty j), smul_apply, ← res_prod_ratio hj]
  exact hy

theorem exists_smul_eq_zero (hj : j ∈ S) {y : FibreSections hF A {j}}
    (hy : restrict hF A (Finset.singleton_subset_iff.2 hj) y = 0) :
    ∃ r : ℕ, (∏ l ∈ S, ratio (({j} : Finset (Frame n)).image Subtype.val ∪ A.chart) j l) ^ r • y =
      0 := by
  have hS : S.Nonempty := ⟨j, hj⟩
  obtain ⟨r, hr⟩ := Sections.exists_smul_eq_zero (ρ := fibreHom (Finset.singleton_nonempty j) hS
    (Finset.singleton_subset_iff.2 hj) (𝟙 A)) (map_one _) (exists_dvd_prod_ratio hj)
    (x := y ⟨Finset.singleton_nonempty j⟩) (by
      rw [← restrict_apply _ _ ⟨hS⟩, hy]
      rfl)
  exact ⟨r, funext fun hS' => hr⟩

theorem exists_generators (hF : IsCoherent F) (A : Site {n + 1}) (j : Frame n) :
    ∃ (m : ℕ) (y : Fin m → FibreSections hF.isQuasiCoherent A {j}),
      ∀ p : Submodule (Functions A.chart) (FibreSections hF.isQuasiCoherent A {j}), (∀ i, y i ∈ p) →
        (∀ k, ∀ z ∈ p, ratio (({j} : Finset (Frame n)).image Subtype.val ∪ A.chart) j k • z ∈ p) →
          p = ⊤ := by
  obtain ⟨m, x, hx⟩ := Sections.exists_generators (hF := hF.isQuasiCoherent) hF
    (fibreSite {j} (Finset.singleton_nonempty j) A)
  refine ⟨m, fun i => single (x i), fun p hp hk => ?_⟩
  have hT : stabiliser p = ⊤ := by
    refine eq_top_of_ratio_mem Finset.subset_union_right (mem_chart (Finset.mem_singleton_self j))
      (fun B hB => by simpa using hB) (by simp [A.image_card]) (fun f z hz => ?_) hk
    exact p.smul_mem f hz
  let p' : Submodule (Functions (fibreSite {j} (Finset.singleton_nonempty j) A).chart)
      (Sections hF.isQuasiCoherent (fibreSite {j} (Finset.singleton_nonempty j) A)) :=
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
def chartRatios (hF : IsCoherent F) (A : Site {n + 1}) :
    GradedCech.ChartRatios (system hF.isQuasiCoherent A) where
  ring S := Functions (S.image Subtype.val ∪ A.chart)
  commRing S := inferInstance
  module S := inferInstanceAs (Module _ (FibreSections hF.isQuasiCoherent A S))
  smulCommClass S := inferInstanceAs (SMulCommClass (Functions (S.image Subtype.val ∪ A.chart))
    (Functions A.chart) (FibreSections hF.isQuasiCoherent A S))
  ratio S j k := ratio _ j k
  ratio_self hj := HilbertKTheory.ratio_self (mem_chart hj)
  ratio_mul k hj hl := HilbertKTheory.ratio_mul (mem_chart hj) (mem_chart hl) k
  res_smul {S T} h j hj k x := by
    refine (restrict_smul h (ratio _ j k) x).trans ?_
    rw [res_ratio _ (mem_chart hj)]
    rfl
  exists_res_eq hj x := exists_restrict_eq hj x
  exists_smul_eq_zero hj _ hy := exists_smul_eq_zero hj hy
  exists_generators := exists_generators hF A

variable (hF A) in
/-- The part of one degree of the sections over an intersection. -/
def part (v : ℤ × ℤ) (S : Finset (Frame n)) :
    (system hF A).obj S →+ ((cechSystem F).obj S).obj (A.up v) where
  toFun x hS := Sections.proj v (x hS)
  map_zero' := funext fun hS => map_zero (Sections.proj (hF := hF) (A := fibreSite S hS.down A) v)
  map_add' _ _ := funext fun hS =>
    map_add (Sections.proj (hF := hF) (A := fibreSite S hS.down A) v) _ _

theorem part_apply (v : ℤ × ℤ) (x : FibreSections hF A S) (hS : PLift S.Nonempty) :
    part hF A v S x hS = Sections.proj v (x hS) := rfl

theorem part_trans (v : ℤ × ℤ) (h : S ⊆ T) (hS : S.Nonempty) (x : (system hF A).obj S) :
    part hF A v T (FinsetComplex.trans (system hF A) h x) =
      (FinsetComplex.trans (cechSystem F) h).app (A.up v) (part hF A v S x) := funext fun hT => by
  refine Eq.trans ?_ (cechSystem_trans_apply h hS _ hT).symm
  refine (congrArg (Sections.proj v) (restrict_apply h hS hT x)).trans ?_
  exact Sections.proj_map _ v _

/-- The parts of a product with a function on the base. -/
theorem exists_part_smul (x : FibreSections hF A S) : ∃ t : Finset (ℤ × ℤ), ∀ t', t ⊆ t' →
    ∀ (f : Functions A.chart) (v : ℤ × ℤ), part hF A v S (f • x : FibreSections hF A S) =
      ∑ w ∈ t', ((cechSystem F).obj S).map (component A f w v) (part hF A w S x) := by
  by_cases hS : S.Nonempty
  · obtain ⟨t, ht⟩ := Sections.exists_proj_eq_zero (x ⟨hS⟩)
    refine ⟨t, fun t' h f v => funext fun hS => ?_⟩
    let ψ : ((cechSystem F).obj S).obj (A.up v) →+ F.obj (fibreSite S hS.down (A.up v)) :=
      ⟨⟨fun x => x hS, rfl⟩, fun _ _ => rfl⟩
    refine Eq.trans ?_ (map_sum ψ _ t').symm
    rw [part_apply, base_smul_apply, ← Sections.sum_of_proj fun w hw => ht w fun hw' => hw (h hw'),
      Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Sections.proj_smul_of]
    show _ = ((cechSystem F).obj S).map (component A f w v) (part hF A w S x) hS
    rw [cechSystem_map_apply (component A f w v)]
    exact map_congr (decompose_res _ f _) _
  · exact ⟨∅, fun t' _ f v => funext fun hS' => (hS hS'.down).elim⟩

variable (hF A) in
/-- The sections of one degree among those of all degrees. -/
def ofPart (v : ℤ × ℤ) (S : Finset (Frame n)) :
    ((cechSystem F).obj S).obj (A.up v) →+ (system hF A).obj S where
  toFun x hS := Sections.of hF (fibreSite S hS.down A) v (x hS)
  map_zero' := funext fun hS => map_zero (Sections.of hF (fibreSite S hS.down A) v)
  map_add' _ _ := funext fun hS => map_add (Sections.of hF (fibreSite S hS.down A) v) _ _

theorem part_ofPart (v : ℤ × ℤ) (x : ((cechSystem F).obj S).obj (A.up v)) :
    part hF A v S (ofPart hF A v S x) = x := funext fun hS =>
  Sections.proj_of (hF := hF) (A := fibreSite S hS.down A) v (x hS)

theorem ofPart_trans (v : ℤ × ℤ) (h : S ⊆ T) (hS : S.Nonempty)
    (x : ((cechSystem F).obj S).obj (A.up v)) :
    ofPart hF A v T ((FinsetComplex.trans (cechSystem F) h).app (A.up v) x) =
      FinsetComplex.trans (system hF A) h (ofPart hF A v S x) := funext fun hT => by
  refine Eq.trans ?_ (restrict_apply h hS hT (ofPart hF A v S x)).symm
  refine (congrArg (Sections.of hF _ v) (cechSystem_trans_apply h hS x hT)).trans ?_
  exact (Sections.map_of (hF := hF) (fibreHom hS hT.down h (𝟙 A)) v (x ⟨hS⟩)).symm

end FibreSections

open FibreSections

variable {hF A} in
/-- The parts of the products of a cochain with functions on the base. -/
theorem exists_part_smul' {i : ℕ} (c : ↑(FinsetComplex.obj (system hF A) i)) :
    ∃ t : Finset (ℤ × ℤ), ∀ (f : Functions A.chart) (v : ℤ × ℤ),
      CechFamilies.part (part hF A v) (f • c) = ∑ w ∈ t, (FinsetComplex.obj (cechSystem F) i).map
        (component A f w v) (CechFamilies.part (part hF A w) c) := by
  choose t ht using fun S => exists_part_smul (FinsetComplex.proj (system hF A) i S c)
  refine ⟨Finset.univ.biUnion t, fun f v => CechFamilies.ext fun S _ => ?_⟩
  rw [CechFamilies.proj_part, map_sum]
  refine Eq.trans ?_ ((ht S _ (Finset.subset_biUnion_of_mem t (Finset.mem_univ S)) f v).trans ?_)
  · exact congrArg _ (map_smul _ f c)
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [app_map, CechFamilies.proj_part]

/-- The higher direct images of a coherent sheaf are finitely generated. -/
theorem exists_generators_directImage (hF : IsCoherent F) (i : ℕ) (A : Site {n + 1}) :
    ∃ (κ : Type) (_ : Fintype κ) (w : κ → ℤ × ℤ) (x : ∀ a, (directImage i F).obj (A.up (w a))),
      ∀ (v : ℤ × ℤ) (y : (directImage i F).obj (A.up v)),
        ∃ f : ∀ a, A.up (w a) ⟶ A.up v, y = ∑ a, (directImage i F).map (f a) (x a) := by
  obtain ⟨s, c, hc, hgen⟩ := OblomkovRozansky.exists_generators_of_finite_homology
    ((FinsetComplex.complex (system hF.isQuasiCoherent A)).sc i)
    ((chartRatios hF A).finite_homology i)
  let P (v : ℤ × ℤ) {j : ℕ} (c : (FinsetComplex.complex (system hF.isQuasiCoherent A)).X j) :
      ((FinsetComplex.complex (cechSystem F)).X j).obj (A.up v) :=
    CechFamilies.part (part hF.isQuasiCoherent A v) c
  have hP : ∀ v j k c, P v ((FinsetComplex.complex (system hF.isQuasiCoherent A)).d j k c) =
      ((FinsetComplex.complex (cechSystem F)).d j k).app (A.up v) (P v c) := fun v j k =>
    CechFamilies.part_complex_d (part_trans v) j k
  choose t ht using fun a => exists_part_smul' (c a)
  have hg : ∀ a w, ((FinsetComplex.complex (cechSystem F)).sc i).g.app (A.up w) (P w (c a)) = 0 :=
    fun a w => (hP w i _ (c a)).symm.trans
      ((congrArg (P w) (hc a)).trans (CechFamilies.part_zero _))
  choose y hy using fun a w => exists_hasClass_of_eq_zero (hg a w)
  refine ⟨(a : Fin s) × t a, inferInstance, fun p => p.2, fun p => y p.1 p.2, fun v z => ?_⟩
  obtain ⟨x, hx⟩ := exists_hasClass z
  have hx0 : (FinsetComplex.d (cechSystem F) i).app (A.up v) x = 0 := by
    have h1 : ∀ j, i + 1 = j → ((FinsetComplex.complex (cechSystem F)).d i j).app (A.up v) x = 0 →
        (FinsetComplex.d (cechSystem F) i).app (A.up v) x = 0 := by
      rintro _ rfl h
      rwa [FinsetComplex.complex_d] at h
    exact h1 _ (CochainComplex.next ℕ i).symm hx.g_eq_zero
  obtain ⟨c₀, hc₀, hx₀⟩ := CechFamilies.exists_cocycle (G := system hF.isQuasiCoherent A)
    (ofPart_trans v) hx0
  obtain ⟨b, η, hη⟩ := hgen c₀ (hc₀ _)
  have hx1 : P v c₀ = x := CechFamilies.ext fun S hS =>
    (CechFamilies.proj_part _ _ _).trans ((congrArg _ (hx₀ S hS)).trans (part_ofPart v _))
  refine ⟨fun p => component A (b p.1) p.2 v, ?_⟩
  have h2 := HasClass.sum (s := Finset.univ) fun (p : (a : Fin s) × t a) _ =>
    (hy p.1 p.2).map (component A (b p.1) p.2 v)
  refine sub_eq_zero.1 ((hx.sub h2).eq_zero_iff.2 ⟨P v η, ?_⟩)
  have h3 : P v (∑ a, b a • c a) = ∑ p : (a : Fin s) × t a,
      ((FinsetComplex.complex (cechSystem F)).X i).map (component A (b p.1) p.2 v)
        (P p.2 (c p.1)) := by
    rw [Fintype.sum_sigma]
    refine (CechFamilies.part_sum _ _ _).trans (Finset.sum_congr rfl fun a _ => ?_)
    exact (ht a (b a) v).trans (Finset.sum_coe_sort (t a) fun w =>
      ((FinsetComplex.complex (cechSystem F)).X i).map (component A (b a) w v) (P w (c a))).symm
  have h4 := (hx1.symm.trans (congrArg (P v) hη)).trans (CechFamilies.part_add _ _ _)
  exact (hP v _ i η).symm.trans (eq_sub_of_add_eq' (h4.trans (congrArg (· + _) h3)).symm)

/-- **The higher direct images of a coherent sheaf are coherent.** -/
theorem IsCoherent.directImage (hF : IsCoherent F) (i : ℕ) : IsCoherent (directImage i F) :=
  have h := hF.isQuasiCoherent.directImage i
  isCoherent_of h.linear (fun _ => h.exists_eq) (fun _ hρ _ => h.exists_map_eq_zero hρ)
    (exists_generators_directImage hF i)

end Supplements.HilbertKTheory

end
