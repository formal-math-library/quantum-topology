import Canon.Lemmas.GeometricCanonicalBasis.Lattice.BasisPullback

/-!
# The lattice of congruent frames

Let `E` be a finite extension of `ℚ_ℓ` with ring of integers `O` and `F` a sheaf of `ℚ̄_ℓ`-modules
with local bases that differ by matrices congruent to the unit matrix. The sections of `F` whose
coordinates with respect to these bases have values in `O` are a lattice in `F`.

## Main definitions

* `CongruentFrames.integralSections`: the sections with integral coordinates.
* `CongruentFrames.lattice`: the lattice.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

section

variable {X : Scheme.{u}} {U : X.ProEt}

/-- Points of weakly étale schemes over `U` with the same image in `U` come from a common point. -/
theorem exists_left_eq_and_left_eq {V V' : X.ProEt} {g : V ⟶ U} {g' : V' ⟶ U} {v : V.left}
    {v' : V'.left} (h : g.left v = g'.left v') :
    ∃ (W : X.ProEt) (k : W ⟶ V) (k' : W ⟶ V') (w : W.left),
      k ≫ g = k' ≫ g' ∧ k.left w = v ∧ k'.left w = v' := by
  obtain ⟨w, hw, hw'⟩ := Scheme.Pullback.exists_preimage_pullback v v' h
  have h₁ (V : X.ProEt) (g : V ⟶ U) : g.left ≫ U.hom = V.hom := Over.w g.hom
  have h₂ : pullback.fst g.left g'.left ≫ V.hom = pullback.snd g.left g'.left ≫ V'.hom := by
    rw [← h₁ V g, ← h₁ V' g', pullback.condition_assoc]
  let k := proEtOver V (pullback.fst g.left g'.left)
  let k' : Scheme.ProEt.mk (pullback.fst g.left g'.left ≫ V.hom) ⟶ V' :=
    MorphismProperty.Over.homMk (pullback.snd _ _) h₂.symm
  exact ⟨_, k, k', w, MorphismProperty.Over.Hom.ext pullback.condition, hw, hw'⟩

/-- A function is continuous if its compositions with the members of a covering are. -/
theorem continuous_of_mem_topology {S : Sieve U} (hS : S ∈ Scheme.ProEt.topology X U) {M : Type}
    [TopologicalSpace M] {r : U.left → M} (h : ∀ ⦃V : X.ProEt⦄ (g : V ⟶ U), S g →
      Continuous (r ∘ g.left)) : Continuous r := by
  have hF : Presieve.IsSheaf (Scheme.ProEt.topology X)
      ((Scheme.ProEt.forget X ⋙ Over.forget _).op ⋙ continuousMapPresheaf.{0, u} M) :=
    (Scheme.ProEt.forget X ⋙ Over.forget _).op_comp_isSheaf_of_isSheaf_type
      (Scheme.ProEt.topology X) (K := Scheme.proetaleTopology) (Presieve.isSheaf_of_le _
        Scheme.proetaleTopology_le_fpqcTopology ((isSheaf_iff_isSheaf_of_type _ _).1
          (isSheaf_fpqcTopology_continuousMapPresheaf M)))
  obtain ⟨t, ht, -⟩ := hF S hS (fun V g hg ↦ ⟨r ∘ g.left, h g hg⟩)
    fun _ _ Z _ _ _ _ _ _ w ↦ ContinuousMap.ext fun z ↦ congrArg (fun k : Z ⟶ U ↦ r (k.left z)) w
  let t : C(U.left, M) := t
  have h₁ : r = t := funext fun x ↦ by
    obtain ⟨V, g, hg, v, rfl⟩ := exists_mem_range_of_mem_topology hS x
    exact (congrArg (fun a : C(V.left, M) ↦ a v) (ht g hg)).symm
  exact h₁ ▸ t.continuous

end

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} {F : AdicSheaf ℓ X} {I : Type*} [Fintype I]
  {U V V' : X.ProEt}

/-- The coordinates of a linear combination. -/
theorem IsLocalBasis.value_sum_smul {e : I → F.val.obj (op U)} (he : IsLocalBasis e) (g : V ⟶ U)
    (x : V.left) {J : Type*} [Fintype J] (a : J → (coefficientSheaf ℓ X).obj.obj (op V))
    (m : J → F.val.obj (op V)) : he.value g x (∑ i, a i • m i) =
      Matrix.vecMul (fun i ↦ coefficientValue (a i) x) (.of fun i ↦ he.value g x (m i)) := by
  refine (map_sum (AddMonoidHom.mk' (he.value g x) (he.value_add g x)) _ _).trans ?_
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) (Matrix.vecMul_eq_sum _ _).symm
  exact he.value_smul g x (a i) (m i)

/-- The coordinates of a linear combination of the members of a basis. -/
theorem IsLocalBasis.value_sum_basis {e : I → F.val.obj (op U)} (he : IsLocalBasis e) (g : V ⟶ U)
    (x : V.left) (a : I → (coefficientSheaf ℓ X).obj.obj (op V)) :
    he.value g x (∑ i, a i • restrictHom F g (e i)) = fun i ↦ coefficientValue (a i) x :=
  congrArg (fun a : I → (coefficientSheaf ℓ X).obj.obj (op V) ↦ fun i ↦ coefficientValue (a i) x)
    (he.coord_eq g rfl)

omit [Fintype I] in
/-- The restriction of the sum of a section and a multiple of a section by a constant. -/
theorem restrictHom_add_const_smul (g : V ⟶ U) (a : PadicAlgCl ℓ) (s t : F.val.obj (op U)) :
    restrictHom F g (s + coefficientConst U a • t) =
      restrictHom F g s + coefficientConst V a • restrictHom F g t := by
  rw [map_add, restrictHom_smul]
  rfl

variable [DecidableEq I] {E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)} (Φ : CongruentFrames E F I)

/-- The coordinates of sections with respect to two frames, at points with the same image, differ by
a matrix congruent to the unit matrix. -/
theorem CongruentFrames.exists_isCongruent {g : V ⟶ U} {g' : V' ⟶ U} {e : I → F.val.obj (op V)}
    (he : e ∈ Φ.frames V) {e' : I → F.val.obj (op V')} (he' : e' ∈ Φ.frames V') {v : V.left}
    {v' : V'.left} (h : g.left v = g'.left v') :
    ∃ M : Matrix I I (PadicAlgCl ℓ), IsCongruent E M ∧ ∀ s : F.val.obj (op U),
      (Φ.isLocalBasis he').value (𝟙 V') v' (restrictHom F g' s) =
        Matrix.vecMul ((Φ.isLocalBasis he).value (𝟙 V) v (restrictHom F g s)) M := by
  obtain ⟨W, k, k', w, hk, rfl, rfl⟩ := exists_left_eq_and_left_eq h
  let b := Φ.isLocalBasis (Φ.restrict_mem k he)
  let b' := Φ.isLocalBasis (Φ.restrict_mem k' he')
  refine ⟨_, Φ.isCongruent (Φ.restrict_mem k he) (Φ.restrict_mem k' he') w, fun s ↦ ?_⟩
  have h₁ : (Φ.isLocalBasis he').value (𝟙 V') (k'.left w) (restrictHom F g' s) =
      b'.value (𝟙 W) w (restrictHom F (k' ≫ g') s) := by
    rw [IsLocalBasis.value_restrict_basis _ b', ← IsLocalBasis.value_restrict,
      restrictHom_restrictHom, Category.comp_id, Category.id_comp]
  have h₂ : (Φ.isLocalBasis he).value (𝟙 V) (k.left w) (restrictHom F g s) =
      b.value (𝟙 W) w (restrictHom F (k ≫ g) s) := by
    rw [IsLocalBasis.value_restrict_basis _ b, ← IsLocalBasis.value_restrict,
      restrictHom_restrictHom, Category.comp_id, Category.id_comp]
  rw [h₁, h₂, ← hk]
  nth_rw 1 [← b.sum_coord (𝟙 W) (restrictHom F (k ≫ g) s)]
  rw [b'.value_sum_smul]
  simp only [restrictHom_id]
  rfl

/-- Every point of an object is in the image of an object with a frame. -/
theorem CongruentFrames.exists_frame (x : U.left) :
    ∃ (V : X.ProEt) (g : V ⟶ U) (e : I → F.val.obj (op V)) (v : V.left),
      e ∈ Φ.frames V ∧ g.left v = x := by
  obtain ⟨S, hS, h⟩ := Φ.exists_mem U
  obtain ⟨V, g, hg, v, hv⟩ := exists_mem_range_of_mem_topology hS x
  obtain ⟨e, he⟩ := h g hg
  exact ⟨V, g, e, v, he, hv⟩

/-- The sections whose coordinates with respect to all frames are integral. -/
def CongruentFrames.integralSections (U : X.ProEt) : AddSubgroup (F.val.obj (op U)) where
  carrier := {s | ∀ ⦃V : X.ProEt⦄ (g : V ⟶ U) ⦃e : I → F.val.obj (op V)⦄ (he : e ∈ Φ.frames V)
    (v : V.left) (i : I),
      (Φ.isLocalBasis he).value (𝟙 V) v (restrictHom F g s) i ∈ integerRing ℓ E}
  add_mem' hs ht V g e he v i := by
    rw [map_add, IsLocalBasis.value_add]
    exact add_mem (hs g he v i) (ht g he v i)
  zero_mem' V g e he v i := by
    rw [map_zero, IsLocalBasis.value_zero]
    exact zero_mem _
  neg_mem' {s} hs V g e he v i := by
    rw [← zero_sub, map_sub, IsLocalBasis.value_sub, map_zero, IsLocalBasis.value_zero, zero_sub]
    exact neg_mem (hs g he v i)

variable {Φ}

/-- A section is integral if every point has a frame in which its coordinates are integral. -/
theorem CongruentFrames.mem_integralSections {s : F.val.obj (op U)}
    (h : ∀ x : U.left, ∃ (V : X.ProEt) (g : V ⟶ U) (e : I → F.val.obj (op V))
      (he : e ∈ Φ.frames V) (v : V.left), g.left v = x ∧ ∀ i,
        (Φ.isLocalBasis he).value (𝟙 V) v (restrictHom F g s) i ∈ integerRing ℓ E) :
    s ∈ Φ.integralSections U := fun V' g' e' he' v' i ↦ by
  obtain ⟨V, g, e, he, v, hv, hs⟩ := h (g'.left v')
  obtain ⟨M, hM, h⟩ := Φ.exists_isCongruent he he' hv
  obtain ⟨w, -, hw⟩ := hM.vecMul_sub_mem fun i ↦ ⟨_, hs i⟩
  rw [h]
  exact Set.mem_of_eq_of_mem (hw i) (w i).2

/-- A section over an object with a frame is integral if its coordinates are integral. -/
theorem CongruentFrames.mem_integralSections_of_mem {e : I → F.val.obj (op U)}
    (he : e ∈ Φ.frames U) {s : F.val.obj (op U)}
    (h : ∀ x i, (Φ.isLocalBasis he).value (𝟙 U) x s i ∈ integerRing ℓ E) :
    s ∈ Φ.integralSections U :=
  mem_integralSections fun x ↦ ⟨U, 𝟙 U, e, he, x, rfl, fun i ↦ by
    rw [restrictHom_id]
    exact h x i⟩

/-- Restrictions of integral sections are integral. -/
theorem CongruentFrames.restrict_mem_integralSections (g : V ⟶ U) {s : F.val.obj (op U)}
    (hs : s ∈ Φ.integralSections U) : restrictHom F g s ∈ Φ.integralSections V :=
  fun W k e he w i ↦ by
    rw [restrictHom_restrictHom]
    exact hs (k ≫ g) he w i

/-- A section is integral if its restrictions to the members of a covering are. -/
theorem CongruentFrames.mem_integralSections_of_local {s : F.val.obj (op U)} {S : Sieve U}
    (hS : S ∈ Scheme.ProEt.topology X U)
    (h : ∀ ⦃V : X.ProEt⦄ (g : V ⟶ U), S g → restrictHom F g s ∈ Φ.integralSections V) :
    s ∈ Φ.integralSections U :=
  mem_integralSections fun x ↦ by
    obtain ⟨V, g, hg, y, rfl⟩ := exists_mem_range_of_mem_topology hS x
    obtain ⟨W, k, e, w, he, rfl⟩ := Φ.exists_frame y
    refine ⟨W, k ≫ g, e, he, w, rfl, fun i ↦ ?_⟩
    have := h g hg k he w i
    rwa [restrictHom_restrictHom] at this

/-- Two sections are equal if their coordinates with respect to all frames are. -/
theorem CongruentFrames.eq_of_value_eq {s t : F.val.obj (op U)}
    (h : ∀ ⦃V : X.ProEt⦄ (g : V ⟶ U) ⦃e : I → F.val.obj (op V)⦄ (he : e ∈ Φ.frames V)
      (v : V.left), (Φ.isLocalBasis he).value (𝟙 V) v (restrictHom F g s) =
        (Φ.isLocalBasis he).value (𝟙 V) v (restrictHom F g t)) : s = t := by
  obtain ⟨S, hS, hU⟩ := Φ.exists_mem U
  refine eq_of_restrictHom_eq F hS fun V g hg ↦ ?_
  obtain ⟨e, he⟩ := hU g hg
  exact (Φ.isLocalBasis he).eq_of_value (𝟙 V) (h g he)

/-- Multiples of integral sections by functions with integral values are integral. -/
theorem CongruentFrames.smul_mem {a : (coefficientSheaf ℓ X).obj.obj (op U)}
    (ha : ∀ x, coefficientValue a x ∈ integerRing ℓ E) {s : F.val.obj (op U)}
    (hs : s ∈ Φ.integralSections U) : a • s ∈ Φ.integralSections U := fun V g e he v i ↦ by
  rw [restrictHom_smul, IsLocalBasis.value_smul]
  exact mul_mem (ha (g.left v)) (hs g he v i)

/-- The members of a frame are integral. -/
theorem CongruentFrames.frame_mem {e : I → F.val.obj (op U)} (he : e ∈ Φ.frames U) (i : I) :
    e i ∈ Φ.integralSections U :=
  mem_integralSections_of_mem he fun x j ↦ by
    have h := (Φ.isLocalBasis he).value_basis (𝟙 U) x i
    rw [restrictHom_id] at h
    rw [h, Pi.single_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]

section

variable [FiniteDimensional ℚ_[ℓ] E]

variable (E) in
/-- A continuous function with values in the ring of integers, as a section of the constant
sheaf. -/
def integralSection (a : C(V.left, PadicAlgCl ℓ)) (ha : ∀ x, a x ∈ integerRing ℓ E) :
    (coefficientSheaf ℓ X).obj.obj (op V) :=
  ⟨⟨a, fun _ ↦ ⟨E, inferInstance, .of_forall fun x ↦ (ha x).1⟩⟩⟩

/-- On a compact object with a frame every section is a linear combination of integral sections. -/
theorem CongruentFrames.exists_eq_combination [CompactSpace U.left] {e : I → F.val.obj (op U)}
    (he : e ∈ Φ.frames U) (s : F.val.obj (op U)) :
    ∃ (n : ℕ) (a : Fin n → PadicAlgCl ℓ) (t : Fin n → F.val.obj (op U)),
      (∀ i, t i ∈ Φ.integralSections U) ∧ s = constantCombination a t := by
  let c := (Φ.isLocalBasis he).coord (𝟙 U) s
  choose n a g hg h using fun i ↦ exists_eq_sum_of_mem_adicFunctions E (c i).down.2
  let σ := Fintype.equivFin (Σ i, Fin (n i))
  let t (j : Σ i, Fin (n i)) : F.val.obj (op U) := integralSection E (g j.1 j.2) (hg _ _) • e j.1
  have hc (i : I) : c i = ∑ k, coefficientConst U (a i k) * integralSection E (g i k) (hg i k) :=
    coefficientSection_ext fun x ↦ (h i x).trans (map_sum (coefficientEval U x)
      (fun k ↦ coefficientConst U (a i k) * integralSection E (g i k) (hg i k)) _).symm
  refine ⟨_, fun j ↦ a (σ.symm j).1 (σ.symm j).2, fun j ↦ t (σ.symm j),
    fun j ↦ smul_mem (hg _ _) (frame_mem he _), ?_⟩
  have h₁ := (Φ.isLocalBasis he).sum_coord (𝟙 U) s
  simp only [restrictHom_id] at h₁
  refine h₁.symm.trans (Eq.trans ?_
    (σ.symm.sum_comp fun j ↦ coefficientConst U (a j.1 j.2) • t j).symm)
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (Φ.isLocalBasis he).coord (𝟙 U) s i = _ from hc i, Finset.sum_smul]
  exact Finset.sum_congr rfl fun k _ ↦ mul_smul _ _ _

variable {ϖ : integerRing ℓ E} (hϖ : ∀ x ∈ E, ‖x‖ < 1 ↔ ‖x‖ ≤ ‖ϖ.1‖)
include hϖ

omit [FiniteDimensional ℚ_[ℓ] E] in
/-- Adic sums of integral sections are unique. -/
theorem CongruentFrames.eq_of_adicSum {s t t' : ℕ → F.val.obj (op U)}
    (ht : ∀ n, t n ∈ Φ.integralSections U ∧ t n = s n + coefficientConst U ϖ.1 • t (n + 1))
    (ht' : ∀ n, t' n ∈ Φ.integralSections U ∧ t' n = s n + coefficientConst U ϖ.1 • t' (n + 1)) :
    t = t' := by
  refine funext fun n ↦ Φ.eq_of_value_eq fun V g e he v ↦ funext fun i ↦ sub_eq_zero.1 ?_
  let b := Φ.isLocalBasis he
  have h (t : ℕ → F.val.obj (op U)) (ht : ∀ n, t n = s n + coefficientConst U ϖ.1 • t (n + 1)) (n) :
      b.value (𝟙 V) v (restrictHom F g (t n)) i = b.value (𝟙 V) v (restrictHom F g (s n)) i +
        ϖ.1 * b.value (𝟙 V) v (restrictHom F g (t (n + 1))) i := by
    rw [ht n, map_add, b.value_add, restrictHom_smul, b.value_smul]
    rfl
  refine eq_zero_of_forall_eq_mul hϖ (x := fun n ↦ b.value (𝟙 V) v (restrictHom F g (t n)) i -
    b.value (𝟙 V) v (restrictHom F g (t' n)) i)
      (fun n ↦ (sub_mem ((ht n).1 g he v i) ((ht' n).1 g he v i)).2) (fun n ↦ ?_) n
  simp only [h t (fun n ↦ (ht n).2) n, h t' (fun n ↦ (ht' n).2) n]
  ring

/-- Over an object with a frame integral sections have adic sums. -/
theorem CongruentFrames.exists_adicSum_of_mem {e : I → F.val.obj (op U)} (he : e ∈ Φ.frames U)
    {s : ℕ → F.val.obj (op U)} (hs : ∀ n, s n ∈ Φ.integralSections U) :
    ∃ t : ℕ → F.val.obj (op U),
      ∀ n, t n ∈ Φ.integralSections U ∧ t n = s n + coefficientConst U ϖ.1 • t (n + 1) := by
  let b := Φ.isLocalBasis he
  choose x hx h using fun i ↦ exists_adicSums hϖ (y := fun n ↦ (b.coord (𝟙 U) (s n) i).down.1)
    fun n u ↦ by
      have := hs n (𝟙 U) he u i
      rw [restrictHom_id] at this
      exact this
  refine ⟨fun n ↦ ∑ i, integralSection E (x i n) (hx i n) • e i, fun n ↦
    ⟨sum_mem fun i _ ↦ smul_mem (hx i n) (frame_mem he i), b.eq_of_value (𝟙 U) fun u ↦ ?_⟩⟩
  have h₁ (n : ℕ) : b.value (𝟙 U) u (∑ i, integralSection E (x i n) (hx i n) • e i) =
      fun i ↦ x i n u := by
    have := b.value_sum_basis (𝟙 U) u fun i ↦ integralSection E (x i n) (hx i n)
    simp only [restrictHom_id] at this
    exact this
  rw [b.value_add, b.value_smul, h₁, h₁]
  exact funext fun i ↦ h i n u

/-- Integral sections have adic sums. -/
theorem CongruentFrames.existsUnique_adicSum {s : ℕ → F.val.obj (op U)}
    (hs : ∀ n, s n ∈ Φ.integralSections U) : ∃! t : ℕ → F.val.obj (op U),
      ∀ n, t n ∈ Φ.integralSections U ∧ t n = s n + coefficientConst U ϖ.1 • t (n + 1) := by
  obtain ⟨S, hS, hU⟩ := Φ.exists_mem U
  choose t ht using fun V (g : V ⟶ U) (hg : S g) ↦ exists_adicSum_of_mem hϖ (hU g hg).some_mem
    fun n ↦ restrict_mem_integralSections g (hs n)
  choose u hu using fun n ↦ exists_restrictHom_eq F hS (fun V g hg ↦ t V g hg n)
    fun V W g hg k ↦ by
      refine congrFun (eq_of_adicSum hϖ (t := fun n ↦ restrictHom F k (t V g hg n)) (fun n ↦
        ⟨restrict_mem_integralSections k (ht V g hg n).1, ?_⟩) (ht W (k ≫ g) _)) n
      rw [(ht V g hg n).2, restrictHom_add_const_smul, restrictHom_restrictHom]
  have h₁ (n : ℕ) : u n ∈ Φ.integralSections U ∧ u n = s n + coefficientConst U ϖ.1 • u (n + 1) :=
    ⟨mem_integralSections_of_local hS fun V g hg ↦ (hu n g hg).symm ▸ (ht V g hg n).1,
      eq_of_restrictHom_eq F hS fun V g hg ↦ by
        rw [restrictHom_add_const_smul, hu n g hg, hu (n + 1) g hg, (ht V g hg n).2]⟩
  exact ⟨u, h₁, fun t' ht' ↦ eq_of_adicSum hϖ ht' h₁⟩

omit hϖ in
variable (Φ) in
/-- Locally every section is a linear combination of integral sections. -/
theorem CongruentFrames.exists_forall_eq_combination (s : F.val.obj (op U)) :
    ∃ S ∈ Scheme.ProEt.topology X U, ∀ ⦃V : X.ProEt⦄ (g : V ⟶ U), S g →
      ∃ (n : ℕ) (a : Fin n → PadicAlgCl ℓ) (t : Fin n → F.val.obj (op V)),
        (∀ i, t i ∈ Φ.integralSections V) ∧ restrictHom F g s = constantCombination a t := by
  let R : Sieve U :=
    { arrows V g := ∃ (n : ℕ) (a : Fin n → PadicAlgCl ℓ) (t : Fin n → F.val.obj (op V)),
        (∀ i, t i ∈ Φ.integralSections V) ∧ restrictHom F g s = constantCombination a t
      downward_closed := fun {V W g} ⟨n, a, t, ht, h⟩ k ↦
        ⟨n, a, fun i ↦ restrictHom F k (t i), fun i ↦ restrict_mem_integralSections k (ht i), by
          rw [← restrictHom_restrictHom, h]
          exact restrictHom_sum_smul F k _ t⟩ }
  obtain ⟨S, hS, hU⟩ := Φ.exists_mem U
  refine ⟨R, (Scheme.ProEt.topology X).transitive hS R fun V g hg ↦ ?_, fun V g hg ↦ hg⟩
  obtain ⟨e, he⟩ := hU g hg
  choose W hW hv using fun v : V.left ↦ exists_isAffineOpen_mem_and_subset (x := v) (U := ⊤) trivial
  refine mem_topology_of_opens W (fun v ↦ ⟨v, (hv v).1⟩) _ fun v ↦ ?_
  have : CompactSpace (proEtOpen V (W v)).left := isCompact_iff_compactSpace.1 (hW v).isCompact
  exact exists_eq_combination (Φ.restrict_mem (proEtOpenι V (W v)) he) _

omit hϖ [FiniteDimensional ℚ_[ℓ] E] in
/-- Integral sections with a linear relation over the ring of integers are zero. -/
theorem CongruentFrames.eq_zero_of_combination {n : ℕ} {a : Fin n → PadicAlgCl ℓ}
    (ha : LinearIndependent (integerRing ℓ E) a) {t : Fin n → F.val.obj (op U)}
    (ht : ∀ i, t i ∈ Φ.integralSections U) (h : constantCombination a t = 0) (i : Fin n) :
    t i = 0 :=
  Φ.eq_of_value_eq fun V g e he v ↦ funext fun j ↦ by
    have h₁ := congrArg (restrictHom F g) h
    rw [map_zero] at h₁
    have h₂ := congrArg ((Φ.isLocalBasis he).value (𝟙 V) v)
      ((restrictHom_sum_smul F g _ t).symm.trans h₁)
    rw [IsLocalBasis.value_sum_smul, IsLocalBasis.value_zero] at h₂
    have h₃ := linearIndependent_iff'.1 ha Finset.univ (fun i ↦ ⟨_, ht i g he v j⟩) ?_ i
      (Finset.mem_univ i)
    · rw [map_zero, IsLocalBasis.value_zero]
      exact congrArg Subtype.val h₃
    · refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) (congrFun h₂ j)
      exact mul_comm _ _

variable (Φ) in
/-- The integral sections form a lattice. -/
def CongruentFrames.lattice : AdicLattice (integerRing ℓ E) ϖ.1 F where
  obj := Φ.integralSections
  map_mem g _ hs := restrict_mem_integralSections g hs
  smul_mem ha _ hs := smul_mem ha hs
  mem_of_local hS h := mem_integralSections_of_local hS h
  exists_eq_combination s := Φ.exists_forall_eq_combination s
  eq_zero_of_combination ha _ ht h := eq_zero_of_combination ha ht h
  existsUnique hs := existsUnique_adicSum hϖ hs

end

end ComparisonTheorems.GeometricCanonicalBasis
