/-
Harmonic cocycles and the cohomology, on a triangulation with primitives on stars.
-/
import Canon.Lemmas.Gauge.ReidemeisterTorsion.StarPrimitives
import Canon.Lemmas.Gauge.ReidemeisterTorsion.FrameChange
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Torsion

/-!
# The cohomology of the trivial connection and the harmonic cocycles

Let `T` be a triangulation with primitives on the open stars
(`Gauge.IsReidemeisterTorsion.HasStarPrimitives`) and `e`, `g` a system of frames of the trivial
connection on it.  The correspondence between closed forms and cocycles identifies the
cohomology of the connection with that of the cochain complex of `T`.  So independent harmonic
cochains that span the harmonic cochains are the harmonic cocycles of bases of the cohomology,
and the harmonic cocycles of given bases are unique: the torsion of the cochain complex in given
bases depends neither on the frames nor on any choice of primitives.

## Main results

* `Gauge.IsReidemeisterTorsion.exists_basis_isHarmonicBasis`: harmonic cochains give bases.
* `Gauge.IsReidemeisterTorsion.IsHarmonicBasis.eq_of_hasStarPrimitives`: uniqueness.
* `Gauge.IsReidemeisterTorsion.value_eq_of_hasStarPrimitives`: one value on one triangulation.
-/

namespace Gauge

open scoped Manifold ContDiff Topology Matrix

open Set

set_option maxSynthPendingDepth 3

namespace IsReidemeisterTorsion

/-- A cochain of degree `q`, given on the faces of dimension `q`, as a function on all sets of
vertices, zero at the others. -/
noncomputable def cochainExt {N r : ℕ} (F : Finset (Finset (Fin N))) (q : ℕ)
    (w : Face F q × Fin r → ℝ) (s : Finset (Fin N)) (i : Fin r) : ℝ :=
  if hs : s ∈ F ∧ s.card = q + 1 then w (⟨s, hs⟩, i) else 0

/-- At a face the extended cochain is the cochain. -/
theorem cochainExt_of_mem {N r : ℕ} {F : Finset (Finset (Fin N))} {q : ℕ}
    (w : Face F q × Fin r → ℝ) {s : Finset (Fin N)} (hs : s ∈ F ∧ s.card = q + 1) (i : Fin r) :
    cochainExt F q w s i = w (⟨s, hs⟩, i) :=
  dif_pos hs

/-- The coboundary matrix is the coboundary of the extended cochain. -/
theorem coboundary_mulVec_cochainExt {N r : ℕ} (F : Finset (Finset (Fin N)))
    (g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) ℝ) (p q : ℕ)
    (w : Face F q × Fin r → ℝ) (a : Finset (Fin N)) (ha : a ∈ F ∧ a.card = p + 1) (i : Fin r) :
    (coboundary F g p q).mulVec w ((⟨a, ha⟩ : Face F p), i) =
      frameCoboundary g (cochainExt F q w) a i :=
  coboundary_mulVec_mk F g p q w a ha i

/-- The combination of the columns of a matrix of cochains. -/
theorem cochainExt_mulVec {N r k : ℕ} (F : Finset (Finset (Fin N))) (q : ℕ)
    (Z : Matrix (Face F q × Fin r) (Fin k) ℝ) (c : Fin k → ℝ) :
    cochainExt F q (Z *ᵥ c) = ∑ j, c j • cochainExt F q fun x => Z x j := by
  funext s i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cochainExt]
  split_ifs with h
  · simp [Matrix.mulVec, dotProduct, mul_comm]
  · simp

/-- Differences of extended cochains. -/
theorem cochainExt_sub {N r : ℕ} (F : Finset (Finset (Fin N))) (q : ℕ)
    (w w' : Face F q × Fin r → ℝ) :
    cochainExt F q (w - w') = cochainExt F q w + (-1 : ℝ) • cochainExt F q w' := by
  funext s i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cochainExt, Pi.sub_apply]
  split_ifs <;> ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {r : ℕ}
  {B : LinearMap.BilinForm ℝ 𝔸} {T : TriangulationB M}
  {e : Finset (Fin T.numVertices) → Fin r → M → 𝔸}
  {g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}

/-- A closed form of the trivial connection has vanishing exterior derivative. -/
theorem extDeriv_eq_zero_of_mem_ker {q : ℕ}
    (η : LinearMap.ker ((Connection.trivial I M G).covariantExtDerivLinear q)) (x : M) :
    Manifold.extDeriv I η.1.1 x = 0 := by
  have h : (Connection.trivial I M G).covariantExtDeriv η.1.1 = 0 := η.2
  rw [Connection.covariantExtDeriv_trivial] at h
  rw [h]
  rfl

/-- A closed form, as a constant family on the stars of the vertices. -/
theorem isStarFamily_const {q : ℕ} (η : LinearMap.ker
    ((Connection.trivial I M G).covariantExtDerivLinear q)) (n : ℕ) :
    IsStarFamily G T n (fun _ => η.1.1) :=
  fun _ _ => isLieForm_of_mem η.1.2 _

omit [IsManifold I ∞ M] in
/-- The alternating sums of a constant family vanish at the edges. -/
theorem cechSum_const_apply {q : ℕ} (η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] 𝔸)
    {s : Finset (Fin T.numVertices)} (hs : s.card = 0 + 2) (x : M) :
    cechSum (fun _ => η) s x = 0 := by
  rw [cechSum_const_eq_zero η hs]
  rfl

omit [IsManifold I ∞ M] in
/-- The alternating sum at a single vertex is the value at the empty set. -/
theorem cechSum_singleton_apply {p : ℕ}
    (κ : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸)
    (v : Fin T.numVertices) (x : M) : cechSum κ {v} x = κ ∅ x := by
  simp [cechSum, Finset.filter_singleton]

/-- Every closed form of the trivial connection corresponds to a cochain. -/
theorem exists_cochain_of_closed (hFS : IsFrameSystem (Connection.trivial I M G) B T e g)
    (hT : HasStarPrimitives I G T) {q : ℕ}
    (η : LinearMap.ker ((Connection.trivial I M G).covariantExtDerivLinear q)) :
    ∃ w, IsDeRhamCocycle (Connection.trivial I M G) T e q 0 (fun _ => η.1.1)
        (cochainExt (faces T) q w) := by
  obtain ⟨c, hc⟩ := exists_isDeRhamCocycle hFS hT (q := 0) (isStarFamily_const η 1)
    (fun s _ x _ => extDeriv_eq_zero_of_mem_ker η x) fun s hs x _ => cechSum_const_apply _ hs x
  refine ⟨fun a => c a.1.1 a.2, hc.congr (fun _ _ _ _ => rfl) fun s hs hcard => ?_⟩
  funext i
  exact (cochainExt_of_mem (fun a : Face (faces T) q × Fin r => c a.1.1 a.2)
    ⟨hs, hcard⟩ i).symm

/-- The cochain of a closed form is a cocycle. -/
theorem coboundary_mulVec_eq_zero (hFS : IsFrameSystem (Connection.trivial I M G) B T e g) {q : ℕ}
    {η : LinearMap.ker ((Connection.trivial I M G).covariantExtDerivLinear q)}
      {w : Face (faces T) q × Fin r → ℝ}
    (h : IsDeRhamCocycle (Connection.trivial I M G) T e q 0 (fun _ => η.1.1)
      (cochainExt (faces T) q w)) :
    (coboundary (faces T) g (q + 1) q).mulVec w = 0 := by
  funext ⟨⟨a, ha⟩, i⟩
  rw [coboundary_mulVec_cochainExt, frameCoboundary_eq_zero hFS
    (fun s hs x _ => cechSum_const_apply _ hs x) h a ha.1 ha.2]
  rfl

/-- A closed form whose cochain is a coboundary is exact. -/
theorem mem_coboundaries_of_cochain_eq [FiniteDimensional ℝ E] [T2Space M]
    [FiniteDimensional ℝ 𝔸] (hFS : IsFrameSystem (Connection.trivial I M G) B T e g) {q : ℕ}
    {η : LinearMap.ker ((Connection.trivial I M G).covariantExtDerivLinear q)}
      {w : Face (faces T) q × Fin r → ℝ}
    (h : IsDeRhamCocycle (Connection.trivial I M G) T e q 0 (fun _ => η.1.1)
      (cochainExt (faces T) q w))
    (hw : ∃ b, w = (coboundary (faces T) g q (q - 1)).mulVec b) :
    η.1.1 ∈ (Connection.trivial I M G).coboundaries q := by
  obtain ⟨b, rfl⟩ := hw
  cases q with
  | zero =>
    rw [coboundary_eq_zero_of_ne (faces T) g (p := 0) (q := 0 - 1) (by omega),
      Matrix.zero_mulVec] at h
    refine (Submodule.mem_bot ℝ).2 (funext fun x => ?_)
    obtain ⟨v, hv⟩ := exists_mem_openStar_singleton T x
    have h1 := h {v} (mem_faces.2 (T.complex.singleton_mem v)) (Finset.card_singleton v) x hv
    ext u
    rw [Subsingleton.elim u 0, h1]
    simp [cochainExt]
  | succ p =>
    obtain ⟨θ, hθ, hθd, hrel⟩ := exists_star_primitive h
    have hb : ∀ t ∈ faces T, t.card = p + 0 + 2 →
        cochainExt (faces T) (p + 1) ((coboundary (faces T) g (p + 1) (p + 1 - 1)).mulVec b) t =
          frameCoboundary g (cochainExt (faces T) (p + 1 - 1) b) t := by
      intro t ht htc
      funext i
      rw [cochainExt_of_mem _ ⟨ht, htc⟩, coboundary_mulVec_cochainExt]
    obtain ⟨β, hβ, hβd, hβeq⟩ := exists_cechSum_eq_of_frameCoboundary hFS (m := 0)
      (fun s _ x _ => cechSum_cechSum_apply θ s x) hrel hb
    obtain ⟨κ, hκ, hκeq⟩ := IsStarFamily.exists_cechSum_eq (n := 0)
      (θ := fun s => θ s - β s) (fun s hs => (hθ s hs).sub (hβ s hs)) fun s hs x hx => by
        rw [cechSum_sub, Pi.sub_apply, hβeq s hs x hx, sub_self]
    have hκmem : κ ∅ ∈ lieAlgebraForms I M G p :=
      IsLieForm.mem (openStarB_empty T ▸ hκ ∅ rfl)
    refine ⟨⟨κ ∅, hκmem⟩, funext fun x => ?_⟩
    change (Connection.trivial I M G).covariantExtDeriv (κ ∅) x = η.1.1 x
    rw [Connection.covariantExtDeriv_trivial]
    obtain ⟨v, hv⟩ := exists_mem_openStar_singleton T x
    have hcard : ({v} : Finset (Fin T.numVertices)).card = 0 + 1 := Finset.card_singleton v
    rw [Manifold.extDeriv_congr_of_eqOn (η' := fun y => θ {v} y - β {v} y) (isOpen_openStar T _)
      (fun y hy => ((cechSum_singleton_apply κ v y).symm.trans (hκeq {v} hcard y hy))) hv]
    exact (IsLieForm.extDeriv_sub (hθ _ hcard) (hβ _ hcard) hv).trans
      (by rw [hθd _ hcard x hv, hβd _ hcard x hv, sub_zero])

/-- The cochain of an exact form is a coboundary. -/
theorem exists_eq_coboundary_of_mem_coboundaries
    (hFS : IsFrameSystem (Connection.trivial I M G) B T e g)
    (hT : HasStarPrimitives I G T) {q : ℕ}
    {η : LinearMap.ker ((Connection.trivial I M G).covariantExtDerivLinear q)}
      {w : Face (faces T) q × Fin r → ℝ}
    (h : IsDeRhamCocycle (Connection.trivial I M G) T e q 0 (fun _ => η.1.1)
      (cochainExt (faces T) q w))
    (hη : η.1.1 ∈ (Connection.trivial I M G).coboundaries q) :
    ∃ b, w = (coboundary (faces T) g q (q - 1)).mulVec b := by
  cases q with
  | zero =>
    refine ⟨0, ?_⟩
    rw [Matrix.mulVec_zero]
    funext ⟨⟨s, hs, hcard⟩, i⟩
    obtain ⟨x, hx⟩ := openStar_nonempty T hs
    have h1 := h s hs hcard x hx
    dsimp only at h1
    rw [(Submodule.mem_bot ℝ).1 hη] at h1
    have h2 := hFS.eq_zero_of_sum_eq_zero hs hx h1.symm
    exact (cochainExt_of_mem w ⟨hs, hcard⟩ i).symm.trans (congrFun h2 i)
  | succ p =>
    obtain ⟨φ, hφ⟩ := hη
    obtain ⟨θ, hθ, hθd, hrel⟩ := exists_star_primitive h
    have hφd : ∀ x, Manifold.extDeriv I φ.1 x = η.1.1 x := fun x => by
      rw [← hφ]
      exact congrFun (Connection.covariantExtDeriv_trivial φ.1).symm x
    obtain ⟨b, hb⟩ := exists_eq_frameCoboundary hFS hT (m := 0) (β := fun s => θ s - φ.1)
      (fun s hs => (hθ s hs).sub (isLieForm_of_mem φ.2 _))
      (fun s hs x hx => by
        rw [IsLieForm.extDeriv_sub (hθ s hs) (isLieForm_of_mem φ.2 _) hx, hθd s hs x hx, hφd,
          sub_self])
      (fun s hs x _ => by
        rw [cechSum_sub, Pi.sub_apply, cechSum_const_apply φ.1 hs x, sub_zero]) hrel
    refine ⟨fun a => b a.1.1 a.2, ?_⟩
    funext ⟨⟨s, hs⟩, i⟩
    rw [coboundary_mulVec_cochainExt, ← cochainExt_of_mem w hs i, hb s hs.1 hs.2]
    unfold frameCoboundary
    refine Finset.sum_congr rfl fun v hv => ?_
    have hcard : (s.erase v).card = p + 1 - 1 + 1 := by
      rw [Finset.card_erase_of_mem hv, hs.2]
      omega
    have hface : s.erase v ∈ faces T := mem_faces.2 (T.down_closed s (mem_faces.1 hs.1) _
      (Finset.erase_subset v s) (Finset.card_pos.1 (by omega)))
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    rw [cochainExt_of_mem _ ⟨hface, hcard⟩]

/-- Every cocycle is the cochain of a closed form. -/
theorem exists_closed_of_cocycle [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ 𝔸]
    (hFS : IsFrameSystem (Connection.trivial I M G) B T e g) {q : ℕ}
      {w : Face (faces T) q × Fin r → ℝ}
    (hw : (coboundary (faces T) g (q + 1) q).mulVec w = 0) :
    ∃ η : LinearMap.ker ((Connection.trivial I M G).covariantExtDerivLinear q),
      IsDeRhamCocycle (Connection.trivial I M G) T e q 0 (fun _ => η.1.1)
        (cochainExt (faces T) q w) := by
  obtain ⟨ζ, hζ, hζd, hζ0, hrel⟩ := exists_family_of_cocycle hFS (p := q) (q := 0)
    (c := cochainExt (faces T) q w) fun t ht htc => by
      funext i
      rw [← coboundary_mulVec_cochainExt (faces T) g (q + 1) q w t ⟨ht, htc⟩ i, hw]
      rfl
  obtain ⟨κ, hκ, hκeq⟩ := hζ.exists_cechSum_eq hζ0
  have hκmem : κ ∅ ∈ lieAlgebraForms I M G q := IsLieForm.mem (openStarB_empty T ▸ hκ ∅ rfl)
  have heq : ∀ s : Finset (Fin T.numVertices), s.card = 0 + 1 → ∀ x ∈ openStarB T s,
      ζ s x = κ ∅ x := by
    intro s hs x hx
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hs
    exact (hκeq {v} hs x hx).symm.trans (cechSum_singleton_apply κ v x)
  refine ⟨⟨⟨κ ∅, hκmem⟩, ?_⟩, hrel.congr heq fun _ _ _ => rfl⟩
  refine LinearMap.mem_ker.2 (funext fun x => ?_)
  change (Connection.trivial I M G).covariantExtDeriv (κ ∅) x = 0
  rw [Connection.covariantExtDeriv_trivial]
  obtain ⟨v, hv⟩ := exists_mem_openStar_singleton T x
  rw [← Manifold.extDeriv_congr_of_eqOn (isOpen_openStar T {v})
    (fun y hy => heq {v} (Finset.card_singleton v) y hy) hv]
  exact hζd {v} (Finset.card_singleton v) x hv

variable {k : ℕ → ℕ} {Z Z' : ∀ q, Matrix (Face (faces T) q × Fin r) (Fin (k q)) ℝ}

/-- **Harmonic cochains give bases of the cohomology.**  Independent cochains that are cocycles,
orthogonal to the coboundaries, and span the harmonic cochains, are the harmonic cocycles of
bases of the cohomology of the trivial connection. -/
theorem exists_basis_isHarmonicBasis [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ 𝔸]
    (hFS : IsFrameSystem (Connection.trivial I M G) B T e g) (hT : HasStarPrimitives I G T)
    (hZ : ∀ q p, coboundary (faces T) g p q * Z q = 0 ∧
      (coboundary (faces T) g q p)ᵀ * Z q = 0)
    (hdet : ∀ q, (laplacian (faces T) g q + Z q * (Z q)ᵀ).det ≠ 0 ∧ ((Z q)ᵀ * Z q).det ≠ 0) :
    ∃ h : ∀ q, Module.Basis (Fin (k q)) ℝ ((Connection.trivial I M G).twistedCohomology q),
      IsHarmonicBasis (Connection.trivial I M G) T e g h Z := by
  classical
  have hcol : ∀ q (j : Fin (k q)), ∃ η : LinearMap.ker
      ((Connection.trivial I M G).covariantExtDerivLinear q),
      IsDeRhamCocycle (Connection.trivial I M G) T e q 0 (fun _ => η.1.1)
          (cochainExt (faces T) q fun x => Z q x j) :=
    fun q j => exists_closed_of_cocycle hFS
      (funext fun x => congrFun (congrFun (hZ q (q + 1)).1 x) j)
  choose η hη using hcol
  have hbasis : ∀ q, ∃ h : Module.Basis (Fin (k q)) ℝ
      ((Connection.trivial I M G).twistedCohomology q),
      ∀ j, (Submodule.Quotient.mk (η q j) : (Connection.trivial I M G).twistedCohomology q) =
        h j := by
    intro q
    obtain ⟨cls, hcls⟩ : ∃ cls : Fin (k q) → (Connection.trivial I M G).twistedCohomology q,
        ∀ j, cls j =
          (Submodule.Quotient.mk (η q j) : (Connection.trivial I M G).twistedCohomology q) :=
      ⟨_, fun _ => rfl⟩
    set L : (Fin (k q) → ℝ) →ₗ[ℝ] (Connection.trivial I M G).twistedCohomology q :=
      Fintype.linearCombination ℝ cls
    have hLapply : ∀ c : Fin (k q) → ℝ, L c =
        (Submodule.Quotient.mk (∑ j, c j • η q j) : (Connection.trivial I M G).twistedCohomology q)
          := fun c => by
      refine (Fintype.linearCombination_apply ℝ cls c).trans ?_
      simp only [hcls]
      exact (map_sum (Submodule.mkQ _) _ _).symm
    have hcorr : ∀ c : Fin (k q) → ℝ, IsDeRhamCocycle (Connection.trivial I M G) T e q 0
        (fun _ => (∑ j, c j • η q j).1.1) (cochainExt (faces T) q (Z q *ᵥ c)) := by
      intro c
      have h1 := IsDeRhamCocycle.sum (A := (Connection.trivial I M G)) (T := T) (e := e) (p := q)
          (q := 0) Finset.univ
        (η := fun j _ => c j • (η q j).1.1)
        (c := fun j => c j • cochainExt (faces T) q fun x => Z q x j)
        fun j _ => (hη q j).smul (c j)
      rw [cochainExt_mulVec]
      convert h1 using 1
      funext s
      simp [Finset.sum_apply]
    have hinj : Function.Injective L := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro c hc
      rw [hLapply] at hc
      have hc' := (Submodule.Quotient.mk_eq_zero _).1 hc
      obtain ⟨b, hb⟩ := exists_eq_coboundary_of_mem_coboundaries hFS hT (hcorr c) hc'
      have h1 : (Z q)ᵀ *ᵥ (Z q *ᵥ c) = 0 := by
        rw [hb, Matrix.mulVec_mulVec, ← Matrix.transpose_transpose (coboundary (faces T) g q _),
          ← Matrix.transpose_mul, (hZ q (q - 1)).2, Matrix.transpose_zero, Matrix.zero_mulVec]
      rw [Matrix.mulVec_mulVec] at h1
      exact Matrix.eq_zero_of_mulVec_eq_zero (hdet q).2 h1
    have hsurj : Function.Surjective L := by
      intro y
      obtain ⟨ζ, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      obtain ⟨w, hw⟩ := exists_cochain_of_closed hFS hT ζ
      set D := coboundary (faces T) g (q + 1) q with hD
      set D' := coboundary (faces T) g q (q - 1) with hD'
      have hDD' : D * D' = 0 := by
        cases q with
        | zero => rw [hD', coboundary_eq_zero_of_ne _ _ (by omega), Matrix.mul_zero]
        | succ p => exact hFS.coboundary_mul_coboundary p
      set u := (laplacian (faces T) g q + Z q * (Z q)ᵀ)⁻¹ *ᵥ w with hu
      have hwu : Dᵀ *ᵥ (D *ᵥ u) + D' *ᵥ (D'ᵀ *ᵥ u) + Z q *ᵥ ((Z q)ᵀ *ᵥ u) = w := by
        simp only [Matrix.mulVec_mulVec]
        rw [← Matrix.add_mulVec, ← Matrix.add_mulVec, hD, hD', ← laplacian, hu,
          Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hdet q).1),
          Matrix.one_mulVec]
      set y := Dᵀ *ᵥ (D *ᵥ u) with hy
      have hy0 : D *ᵥ y = 0 := by
        have h1 := congrArg (fun z => D *ᵥ z) hwu
        simp only [Matrix.mulVec_add] at h1
        rw [Matrix.mulVec_mulVec _ D D', hDD', Matrix.zero_mulVec, Matrix.mulVec_mulVec _ D (Z q),
          (hZ q (q + 1)).1, Matrix.zero_mulVec, add_zero, add_zero,
          coboundary_mulVec_eq_zero hFS hw] at h1
        exact h1
      have hy1 : y = 0 := by
        refine dotProduct_self_eq_zero.1 ?_
        conv_lhs => arg 1; rw [hy]
        rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hy0, dotProduct_zero]
      rw [hy1, zero_add] at hwu
      refine ⟨(Z q)ᵀ *ᵥ u, ?_⟩
      rw [hLapply]
      refine ((Submodule.Quotient.eq _).2 ?_).symm
      refine Submodule.mem_comap.2 (mem_coboundaries_of_cochain_eq hFS
        (η := ζ - ∑ j, ((Z q)ᵀ *ᵥ u) j • η q j) (w := w - Z q *ᵥ ((Z q)ᵀ *ᵥ u)) ?_
        ⟨D'ᵀ *ᵥ u, sub_eq_iff_eq_add.2 hwu.symm⟩)
      rw [cochainExt_sub]
      convert hw.add ((hcorr ((Z q)ᵀ *ᵥ u)).smul (-1)) using 1
      funext s
      simp [sub_eq_add_neg]
    refine ⟨Module.Basis.ofEquivFun (LinearEquiv.ofBijective L ⟨hinj, hsurj⟩).symm, fun j => ?_⟩
    rw [Module.Basis.coe_ofEquivFun, ← hcls j]
    exact (Fintype.linearCombination_apply_single ℝ cls j 1).trans (one_smul ℝ _) |>.symm
  choose h hh using hbasis
  exact ⟨h, fun q => ⟨hZ q, fun j => ⟨η q j, hh q j, hη q j⟩⟩⟩

/-- **The harmonic cocycles of given bases are unique**, on a triangulation with primitives on
the open stars. -/
theorem IsHarmonicBasis.eq_of_hasStarPrimitives
    (hFS : IsFrameSystem (Connection.trivial I M G) B T e g)
    (hT : HasStarPrimitives I G T)
    {h : ∀ q, Module.Basis (Fin (k q)) ℝ ((Connection.trivial I M G).twistedCohomology q)}
    (hZ : IsHarmonicBasis (Connection.trivial I M G) T e g h Z)
      (hZ' : IsHarmonicBasis (Connection.trivial I M G) T e g h Z') : Z = Z' := by
  funext q
  ext x j
  obtain ⟨η, hη, hc⟩ := (hZ q).2 j
  obtain ⟨η', hη', hc'⟩ := (hZ' q).2 j
  have hd : (η - η').1.1 ∈ (Connection.trivial I M G).coboundaries q :=
    Submodule.mem_comap.1 ((Submodule.Quotient.eq _).1 (hη.trans hη'.symm))
  set z : Face (faces T) q × Fin r → ℝ := (fun a => Z q a j) - fun a => Z' q a j with hz
  have hrel : IsDeRhamCocycle (Connection.trivial I M G) T e q 0 (fun _ => (η - η').1.1)
      (cochainExt (faces T) q z) := by
    rw [hz, cochainExt_sub]
    have hc₁ : IsDeRhamCocycle (Connection.trivial I M G) T e q 0 (fun _ => η.1.1)
        (cochainExt (faces T) q fun a => Z q a j) := hc
    have hc₂ : IsDeRhamCocycle (Connection.trivial I M G) T e q 0 (fun _ => η'.1.1)
        (cochainExt (faces T) q fun a => Z' q a j) := hc'
    convert hc₁.add (hc₂.smul (-1)) using 1
    funext s
    simp [sub_eq_add_neg]
  obtain ⟨b, hb⟩ := exists_eq_coboundary_of_mem_coboundaries hFS hT hrel hd
  have horth : (coboundary (faces T) g q (q - 1))ᵀ *ᵥ z = 0 := by
    funext a
    have h1 := congrFun (congrFun ((hZ q).1 (q - 1)).2 a) j
    have h2 := congrFun (congrFun ((hZ' q).1 (q - 1)).2 a) j
    rw [hz, Matrix.mulVec_sub, Pi.sub_apply]
    exact (congrArg₂ (· - ·) h1 h2).trans (sub_self 0)
  have hz0 : z = 0 := by
    refine dotProduct_self_eq_zero.1 ?_
    nth_rewrite 2 [hb]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, horth, zero_dotProduct]
  exact sub_eq_zero.1 (congrFun hz0 x)

/-- **One torsion on one triangulation.**  On a triangulation with primitives on the open stars,
all systems of frames and harmonic cocycles of the same bases of the cohomology give the same
torsion of the cochain complex. -/
theorem value_eq_of_hasStarPrimitives {r' : ℕ}
    {e' : Finset (Fin T.numVertices) → Fin r' → M → 𝔸}
    {g' : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r') (Fin r') ℝ}
    {W : ∀ q, Matrix (Face (faces T) q × Fin r') (Fin (k q)) ℝ}
    (hFS : IsFrameSystem (Connection.trivial I M G) B T e g)
      (hFS' : IsFrameSystem (Connection.trivial I M G) B T e' g')
    (hT : HasStarPrimitives I G T)
    {h : ∀ q, Module.Basis (Fin (k q)) ℝ ((Connection.trivial I M G).twistedCohomology q)}
    (hZ : IsHarmonicBasis (Connection.trivial I M G) T e g h Z)
      (hW : IsHarmonicBasis (Connection.trivial I M G) T e' g' h W)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ faces T) :
    value (faces T) g' W = value (faces T) g Z := by
  obtain rfl := hFS.rank_eq hFS' hs
  obtain ⟨Z₁, h1, -, h3⟩ := hFS.exists_isHarmonicBasis hFS' hZ
  rw [hW.eq_of_hasStarPrimitives hFS' hT h1]
  exact h3

end IsReidemeisterTorsion

end Gauge
