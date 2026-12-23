/-
Projective resolutions with linearly growing bounds.
-/
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.Refinements
import Mathlib.CategoryTheory.Abelian.Refinements

/-!
# Projective resolutions with linearly growing bounds

Let `Low m` be classes of objects of an abelian category, to be thought of as zero up to degree
`m`. An object is resolvable at `m` with slope `D` when it has a projective cover in `Low m`
whose kernel is again resolvable, at `m + D`. Resolvable objects are closed under extensions, and
a complex bounded above whose terms are resolvable with bounds of slope `-D` has a quasi-
isomorphism from a complex of projectives bounded above with bounds of slope `-D`.

## Main results

* `FloerLinks.isResolvable_of_shortExact`: the horseshoe lemma.
* `FloerLinks.exists_projective_resolution_bounded`: resolutions of complexes.
-/

universe v u

open CategoryTheory Limits

namespace FloerLinks

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The object `X` has a projective resolution whose `p`-th term lies in `Low (m + p D)`, built
from covers: the object has a cover in `Low m` with kernel resolvable at `m + D`. -/
def IsResolvable (Low : ℤ → ObjectProperty A) (D m : ℤ) (X : A) : Prop :=
  ∃ S : ℤ → ObjectProperty A, S m X ∧
    ∀ n Y, S n Y → ∃ (P : A) (π : P ⟶ Y),
      Projective P ∧ Low n P ∧ Epi π ∧ S (n + D) (kernel π)

variable {Low : ℤ → ObjectProperty A} {D : ℤ}

/-- A resolvable object has a cover with resolvable kernel. -/
theorem IsResolvable.exists_cover {m : ℤ} {X : A} (h : IsResolvable Low D m X) :
    ∃ (P : A) (π : P ⟶ X),
      Projective P ∧ Low m P ∧ Epi π ∧ IsResolvable Low D (m + D) (kernel π) := by
  obtain ⟨S, hX, hS⟩ := h
  obtain ⟨P, π, h1, h2, h3, h4⟩ := hS m X hX
  exact ⟨P, π, h1, h2, h3, S, h4, hS⟩

/-- Zero objects are resolvable. -/
theorem isResolvable_of_isZero (hzero : ∀ n (X : A), IsZero X → Low n X) (m : ℤ) {X : A}
    (hX : IsZero X) : IsResolvable Low D m X := by
  refine ⟨fun _ Y => IsZero Y, hX, fun n Y hY => ⟨Y, 𝟙 Y, hY.projective, hzero n Y hY,
    inferInstance, ?_⟩⟩
  exact isZero_kernel_of_mono (𝟙 Y)

/-- The horseshoe lemma: resolvable objects are closed under extensions. -/
theorem isResolvable_of_shortExact (hsum : ∀ n (X Y : A), Low n X → Low n Y → Low n (X ⊞ Y))
    {m : ℤ} {T : ShortComplex A} (hT : T.ShortExact) (h₁ : IsResolvable Low D m T.X₁)
    (h₃ : IsResolvable Low D m T.X₃) : IsResolvable Low D m T.X₂ := by
  refine ⟨fun n Y => ∃ U : ShortComplex A, U.ShortExact ∧ U.X₂ = Y ∧
    IsResolvable Low D n U.X₁ ∧ IsResolvable Low D n U.X₃, ⟨T, hT, rfl, h₁, h₃⟩, ?_⟩
  rintro n _ ⟨U, hU, rfl, hU₁, hU₃⟩
  have := hU.mono_f
  have := hU.epi_g
  obtain ⟨P₁, p₁, _, hP₁, _, hK₁⟩ := hU₁.exists_cover
  obtain ⟨P₃, p₃, _, hP₃, _, hK₃⟩ := hU₃.exists_cover
  let σ : P₃ ⟶ U.X₂ := Projective.factorThru p₃ U.g
  have hσ : σ ≫ U.g = p₃ := Projective.factorThru_comp _ _
  let q : P₁ ⊞ P₃ ⟶ U.X₂ := biprod.desc (p₁ ≫ U.f) σ
  let a : kernel p₁ ⟶ kernel q := kernel.lift q (kernel.ι p₁ ≫ biprod.inl) (by simp [q])
  have hqg : q ≫ U.g = biprod.snd ≫ p₃ := by ext <;> simp [q, hσ]
  let b : kernel q ⟶ kernel p₃ := kernel.lift p₃ (kernel.ι q ≫ biprod.snd) (by
    rw [Category.assoc, ← hqg, kernel.condition_assoc, zero_comp])
  have hab : a ≫ b = 0 := by
    ext
    simp [a, b]
  refine ⟨P₁ ⊞ P₃, q, inferInstance, hsum n _ _ hP₁ hP₃, ?_, ShortComplex.mk a b hab, ?_, rfl,
    hK₁, hK₃⟩
  · rw [epi_iff_surjective_up_to_refinements]
    intro A' y
    obtain ⟨A₁, π₁, _, z, hz⟩ := surjective_up_to_refinements_of_epi p₃ (y ≫ U.g)
    obtain ⟨w, hw⟩ : ∃ w : A₁ ⟶ U.X₁, w ≫ U.f = π₁ ≫ y - z ≫ σ :=
      ⟨hU.exact.lift _ (by simp [hz, hσ]), hU.exact.lift_f _ _⟩
    obtain ⟨A₂, π₂, _, w', hw'⟩ := surjective_up_to_refinements_of_epi p₁ w
    refine ⟨A₂, π₂ ≫ π₁, inferInstance, biprod.lift w' (π₂ ≫ z), ?_⟩
    simp only [q, biprod.lift_desc, Category.assoc]
    rw [← Category.assoc w' p₁, ← hw', Category.assoc, hw]
    simp
  · refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
    · rw [ShortComplex.exact_iff_exact_up_to_refinements]
      intro A' x hx
      refine ⟨A', 𝟙 _, inferInstance, kernel.lift p₁ (x ≫ kernel.ι q ≫ biprod.fst) ?_, ?_⟩
      · have hs : x ≫ kernel.ι q ≫ biprod.snd = 0 := by
          have := hx =≫ kernel.ι p₃
          simpa [b] using this
        rw [← cancel_mono U.f]
        have hd : biprod.fst ≫ p₁ ≫ U.f + biprod.snd ≫ σ = q := by ext <;> simp [q]
        have hq : x ≫ kernel.ι q ≫ (biprod.fst ≫ p₁ ≫ U.f + biprod.snd ≫ σ) = 0 :=
          (congrArg (fun m => x ≫ kernel.ι q ≫ m) hd).trans (by simp)
        simpa [reassoc_of% hs] using hq
      · refine (cancel_mono (kernel.ι q)).1 (biprod.hom_ext _ _ ?_ ?_)
        · simp [a]
        · have := hx =≫ kernel.ι p₃
          simpa [a, b] using this
    · have : Mono (a ≫ kernel.ι q) := by
        simp only [a, kernel.lift_ι]
        infer_instance
      exact mono_of_mono a (kernel.ι q)
    · show Epi b
      rw [epi_iff_surjective_up_to_refinements]
      intro A' z
      obtain ⟨w, hw⟩ : ∃ w : A' ⟶ U.X₁, w ≫ U.f = -(z ≫ kernel.ι p₃ ≫ σ) :=
        ⟨hU.exact.lift _ (by simp [hσ]), hU.exact.lift_f _ _⟩
      obtain ⟨A₁, π₁, _, w', hw'⟩ := surjective_up_to_refinements_of_epi p₁ w
      refine ⟨A₁, π₁, inferInstance,
        kernel.lift q (biprod.lift w' (π₁ ≫ z ≫ kernel.ι p₃)) ?_, ?_⟩
      · simp only [q, biprod.lift_desc, Category.assoc]
        rw [← Category.assoc w' p₁, ← hw', Category.assoc, hw]
        simp
      · ext
        simp [b]

section Complex

variable (Low) (D) (b : ℤ) (K : CochainComplex A ℤ)

/-- A step of the construction at the place `i`: the object `Z` of pairs of cocycles of the cone,
with its map to the term of the complex, the lift `l` of the differential into it and a cover
with resolvable kernel, of bound `b - D i`. -/
structure ResolutionStage (i : ℤ) where
  /-- The cocycles of the cone. -/
  Z : A
  /-- The map to the complex. -/
  v : Z ⟶ K.X i
  /-- The lift of the differential. -/
  l : ∀ j, K.X j ⟶ Z
  /-- It lifts the differential. -/
  l_v : ∀ j, l j ≫ v = K.d j i
  /-- It vanishes on boundaries. -/
  d_l : ∀ j j', K.d j' j ≫ l j = 0
  /-- The term of the resolution. -/
  P : A
  /-- The cover. -/
  π : P ⟶ Z
  /-- The term is projective. -/
  projective : Projective P
  /-- The term is bounded. -/
  low : Low (b - D * i) P
  /-- The cover is epi. -/
  epi : Epi π
  /-- The kernel is resolvable one step further. -/
  ker : IsResolvable Low D (b - D * i + D) (kernel π)

variable {Low D b K}

/-- The comparison of two neighbouring stages: a map `u` of the cocycles into the next term that
makes them the kernel of the differential of the cone. -/
def ResolutionStage.IsLink {i : ℤ} (t : ResolutionStage Low D b K i)
    (s : ResolutionStage Low D b K (i + 1)) : Prop :=
  ∃ u : t.Z ⟶ s.P, u ≫ s.π = t.v ≫ s.l i ∧ (∀ j, t.l j ≫ u = 0) ∧
    (∀ (T : A) (z : T ⟶ t.Z), z ≫ u = 0 → z ≫ t.v = 0 → z = 0) ∧
    ∀ (T : A) (r : T ⟶ s.P) (x : T ⟶ K.X i), r ≫ s.π = x ≫ s.l i →
      ∃ z : T ⟶ t.Z, z ≫ u = r ∧ z ≫ t.v = x

/-- A stage has a neighbour below it. -/
theorem ResolutionStage.exists_link (hsum : ∀ n (X Y : A), Low n X → Low n Y → Low n (X ⊞ Y))
    {i : ℤ} (hK : IsResolvable Low D (b - D * i) (K.X i))
    (s : ResolutionStage Low D b K (i + 1)) :
    ∃ t : ResolutionStage Low D b K i, t.IsLink s := by
  have := s.epi
  let φ : s.P ⊞ K.X i ⟶ s.Z := biprod.desc s.π (-s.l i)
  have hφ : biprod.fst ≫ s.π - biprod.snd ≫ s.l i = φ := by ext <;> simp [φ]
  let a : kernel s.π ⟶ kernel φ := kernel.lift φ (kernel.ι s.π ≫ biprod.inl) (by simp [φ])
  have hpr : a ≫ kernel.ι φ ≫ biprod.snd = 0 := by simp [a]
  let T := ShortComplex.mk a (kernel.ι φ ≫ biprod.snd) hpr
  have hT : T.ShortExact := by
    refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
    · rw [ShortComplex.exact_iff_exact_up_to_refinements]
      intro A' x (hx : x ≫ kernel.ι φ ≫ biprod.snd = 0)
      refine ⟨A', 𝟙 _, inferInstance, kernel.lift s.π (x ≫ kernel.ι φ ≫ biprod.fst) ?_, ?_⟩
      · have h : x ≫ kernel.ι φ ≫ (biprod.fst ≫ s.π - biprod.snd ≫ s.l i) = 0 :=
          (congrArg (fun m => x ≫ kernel.ι φ ≫ m) hφ).trans (by simp)
        simpa [reassoc_of% hx] using h
      · refine (cancel_mono (kernel.ι φ)).1 (biprod.hom_ext _ _ ?_ ?_)
        · simp [T, a]
        · simpa [T, a] using hx
    · have : Mono (a ≫ kernel.ι φ) := by
        simp only [a, kernel.lift_ι]
        infer_instance
      exact mono_of_mono a (kernel.ι φ)
    · show Epi (kernel.ι φ ≫ biprod.snd)
      rw [epi_iff_surjective_up_to_refinements]
      intro A' x
      obtain ⟨A₁, π₁, _, r, hr⟩ := surjective_up_to_refinements_of_epi s.π (x ≫ s.l i)
      exact ⟨A₁, π₁, inferInstance, kernel.lift φ (biprod.lift r (π₁ ≫ x)) (by simp [φ, ← hr]),
        by simp⟩
  have hker := s.ker
  rw [show b - D * (i + 1) + D = b - D * i by ring] at hker
  obtain ⟨P, π, h1, h2, h3, h4⟩ :=
    (isResolvable_of_shortExact hsum hT hker hK : IsResolvable Low D _ (kernel φ)).exists_cover
  refine ⟨{
    Z := kernel φ
    v := kernel.ι φ ≫ biprod.snd
    l := fun j => kernel.lift φ (biprod.lift 0 (K.d j i)) (by simp [φ, s.d_l i j])
    l_v := fun j => by simp
    d_l := fun j j' => by
      refine (cancel_mono (kernel.ι φ)).1 (biprod.hom_ext _ _ ?_ ?_) <;> simp
    P := P
    π := π
    projective := h1
    low := h2
    epi := h3
    ker := h4 }, kernel.ι φ ≫ biprod.fst, ?_, fun j => by simp, ?_, ?_⟩
  · have h : kernel.ι φ ≫ (biprod.fst ≫ s.π - biprod.snd ≫ s.l i) = 0 :=
      (congrArg (fun m => kernel.ι φ ≫ m) hφ).trans (kernel.condition φ)
    simpa [sub_eq_zero] using h
  · intro T z h1 h2
    exact (cancel_mono (kernel.ι φ)).1
      (biprod.hom_ext _ _ (by simpa using h1) (by simpa using h2))
  · intro T r x h
    exact ⟨kernel.lift φ (biprod.lift r x) (by simp [φ, h]), by simp, by simp⟩

/-- A family defined by a step downwards from a bound. -/
def stagesBelow {F : ℤ → Sort*} (N : ℤ) (top : ∀ i, N ≤ i → F i)
    (next : ∀ i, F (i + 1) → F i) (i : ℤ) : F i :=
  if h : N ≤ i then top i h else next i (stagesBelow N top next (i + 1))
termination_by (N - i).toNat

/-- Its values at and above the bound. -/
theorem stagesBelow_of_le {F : ℤ → Sort*} {N : ℤ} (top : ∀ i, N ≤ i → F i)
    (next : ∀ i, F (i + 1) → F i) (i : ℤ) (h : N ≤ i) :
    stagesBelow N top next i = top i h := by
  rw [stagesBelow, dif_pos h]

/-- Its values below the bound. -/
theorem stagesBelow_of_not_le {F : ℤ → Sort*} {N : ℤ} (top : ∀ i, N ≤ i → F i)
    (next : ∀ i, F (i + 1) → F i) (i : ℤ) (h : ¬N ≤ i) :
    stagesBelow N top next i = next i (stagesBelow N top next (i + 1)) := by
  rw [stagesBelow, dif_neg h]

open ZeroObject in
/-- A family of linked stages: zero stages above the bound `N` of the complex. -/
theorem exists_resolutionStages (hsum : ∀ n (X Y : A), Low n X → Low n Y → Low n (X ⊞ Y))
    (hzero : ∀ n (X : A), IsZero X → Low n X) (N : ℤ) (hN : ∀ i, N ≤ i → IsZero (K.X i))
    (hK : ∀ i, IsResolvable Low D (b - D * i) (K.X i)) :
    ∃ s : ∀ i, ResolutionStage Low D b K i,
      (∀ i, N ≤ i → IsZero (s i).P) ∧ ∀ i, (s i).IsLink (s (i + 1)) := by
  let top (i : ℤ) (hi : N ≤ i) : ResolutionStage Low D b K i :=
    { Z := 0, v := 0, l := fun _ => 0
      l_v := fun j => (hN i hi).eq_of_tgt _ _
      d_l := fun _ _ => comp_zero
      P := 0, π := 0
      projective := (isZero_zero A).projective
      low := hzero _ _ (isZero_zero A)
      epi := ⟨fun _ _ _ => (isZero_zero A).eq_of_src _ _⟩
      ker := isResolvable_of_isZero hzero _ (IsZero.of_mono (kernel.ι _) (isZero_zero A)) }
  choose next hnext using fun i => ResolutionStage.exists_link hsum (hK i) (i := i)
  let s : ∀ i, ResolutionStage Low D b K i := stagesBelow N top next
  refine ⟨s, fun i hi => ?_, fun i => ?_⟩
  · simp only [s, stagesBelow_of_le _ _ i hi]
    exact isZero_zero A
  · by_cases hi : N ≤ i
    · simp only [s, stagesBelow_of_le _ _ _ hi, stagesBelow_of_le _ _ _ (le_trans hi (by omega : i ≤ i + 1))]
      refine ⟨0, (isZero_zero A).eq_of_src _ _, fun j => comp_zero,
        fun T z _ _ => (isZero_zero A).eq_of_tgt _ _, fun T r x _ => ⟨0, ?_, ?_⟩⟩
      · exact (isZero_zero A).eq_of_tgt _ _
      · exact (hN i hi).eq_of_tgt _ _
    · simp only [s, stagesBelow_of_not_le _ _ _ hi]
      exact hnext i _

/-- A complex bounded above with resolvable terms, of bounds of slope `-D`, has a quasi-
isomorphism from a complex of projectives with the same bounds. -/
theorem exists_projective_resolution_bounded
    (hsum : ∀ n (X Y : A), Low n X → Low n Y → Low n (X ⊞ Y))
    (hzero : ∀ n (X : A), IsZero X → Low n X) (K : CochainComplex A ℤ) (b N : ℤ)
    (hN : ∀ i, N ≤ i → IsZero (K.X i))
    (hK : ∀ i, IsResolvable Low D (b - D * i) (K.X i)) :
    ∃ (R : CochainComplex A ℤ) (ε : R ⟶ K), QuasiIso ε ∧ R.IsKProjective ∧
      (∀ i, Projective (R.X i)) ∧ (∀ i, N ≤ i → IsZero (R.X i)) ∧
      ∀ i, Low (b - D * i) (R.X i) := by
  obtain ⟨s, hsN, hlink⟩ := exists_resolutionStages hsum hzero N hN hK
  choose u hu hl hmono hex using hlink
  have hd : ∀ i, ((s i).π ≫ u i) ≫ (s (i + 1)).π ≫ u (i + 1) = 0 := fun i => by
    simp [reassoc_of% (hu i), hl (i + 1) i]
  let R : CochainComplex A ℤ := CochainComplex.of (fun i => (s i).P) (fun i => (s i).π ≫ u i) hd
  have hRd : ∀ i, R.d i (i + 1) = (s i).π ≫ u i := fun i => CochainComplex.of_d (fun i => (s i).P) (fun i => (s i).π ≫ u i) i
  let ε : R ⟶ K :=
    { f := fun i => (s i).π ≫ (s i).v
      comm' := fun i j (hij : i + 1 = j) => by
        subst hij
        rw [hRd]
        simp [reassoc_of% (hu i), (s (i + 1)).l_v i] }
  have hq : ∀ m : ℤ, QuasiIsoAt ε (m + 1) := fun m => by
    have := (s m).epi
    have := (s (m + 1)).epi
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have : Mono (HomologicalComplex.homologyMap ε (m + 1)) := by
      rw [HomologicalComplex.mono_homologyMap_iff_up_to_refinements ε m (m + 1) (m + 1 + 1)
        (by simp) (by simp)]
      intro T x hx y hy
      rw [hRd] at hx
      replace hy : x ≫ (s (m + 1)).π ≫ (s (m + 1)).v = y ≫ K.d m (m + 1) := hy
      have h0 : x ≫ (s (m + 1)).π - y ≫ (s (m + 1)).l m = 0 := hmono (m + 1) T _
        (by simpa [hl (m + 1) m] using hx)
        (by simp [hy, (s (m + 1)).l_v m])
      obtain ⟨z, hz, -⟩ := hex m T x y (sub_eq_zero.1 h0)
      obtain ⟨T', π, hπ, x', hx'⟩ := surjective_up_to_refinements_of_epi (s m).π z
      refine ⟨T', π, hπ, x', ?_⟩
      rw [hRd, ← hz, reassoc_of% hx']
    have : Epi (HomologicalComplex.homologyMap ε (m + 1)) := by
      rw [HomologicalComplex.epi_homologyMap_iff_up_to_refinements ε m (m + 1) (m + 1 + 1)
        (by simp) (by simp)]
      intro T y hy
      have h0 : y ≫ (s (m + 1 + 1)).l (m + 1) = 0 := hmono (m + 1 + 1) T _
        (by simp [hl (m + 1 + 1) (m + 1)])
        (by simp [(s (m + 1 + 1)).l_v (m + 1), hy])
      obtain ⟨z, hz, hz'⟩ := hex (m + 1) T 0 y (by rw [zero_comp, h0])
      obtain ⟨T', π, hπ, x, hx⟩ := surjective_up_to_refinements_of_epi (s (m + 1)).π z
      refine ⟨T', π, hπ, x, ?_, 0, ?_⟩
      · rw [hRd, ← reassoc_of% hx, hz, comp_zero]
      · show π ≫ y = x ≫ ((s (m + 1)).π ≫ (s (m + 1)).v) + 0 ≫ K.d m (m + 1)
        rw [zero_comp, add_zero, ← reassoc_of% hx, hz']
    exact isIso_of_mono_of_epi _
  have hP : ∀ i, Projective (R.X i) := fun i => (s i).projective
  have : R.IsStrictlyLE N :=
    (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi => hsN i (le_of_lt hi)
  exact ⟨R, ε, ⟨fun i => sub_add_cancel i 1 ▸ hq (i - 1)⟩,
    CochainComplex.isKProjective_of_projective R N, hP, hsN, fun i => (s i).low⟩

end Complex

end FloerLinks
