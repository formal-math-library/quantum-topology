/-
Gauge equivalence of connections on a surface bundle through their transports.
-/
import Canon.Lemmas.Covering.TransportConj
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.FlatTransport
import Canon.Lemmas.Gauge.PrincipalDivision
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Gauge equivalence through transports

A gauge transformation has a coordinate `k` over chosen points `q`, with `φ (q y) = q y · k y`,
and it pulls a connection back to the connection whose transport is the gauge transform by `k`.
Conversely such a function on the surface comes from a gauge transformation.  So connections
with horizontal sections near every point are gauge equivalent exactly when their holonomies are
conjugate, and the stabiliser of one is the product over the components of the centralisers of
its holonomies.

## Main results

* `ChernSimons.SurfaceBundle.IsFlatTransport.pullback`, `IsFlatTransport.change`
* `ChernSimons.SurfaceBundle.exists_isPullback_of_gauge_eq`, `exists_isPullback_of_conj`,
  `exists_isPullback_iff`
* `ChernSimons.SurfaceBundle.isPullback_self_iff`, `stabiliser_eq_central_iff`
-/

open Bundle MulOpposite Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.SurfaceBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] {P : SurfaceBundle I G} {A A' : P.Connection}
  {U : Set P.surface.carrier} {s : P.surface.carrier → P.bundle.E}
  {q : P.surface.carrier → P.bundle.E} {τ τ' : PathTransport P.surface.carrier G}

section Moved

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {N : Type} [TopologicalSpace N] [ChartedSpace K N]

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
/-- A connection on the velocity of `S · κ` is `Ad κ⁻¹` of its value on the velocity of `S`, plus
the logarithmic derivative of `κ`. -/
theorem connection_mfderiv_smul (A : P.Connection) {Φ S : N → P.bundle.E} {κ : N → G} {n : N}
    (hκ : MDifferentiableAt J I κ n) (hS : MDifferentiableAt J P.IQ S n)
    (heq : Φ =ᶠ[𝓝 n] fun m => op (κ m) • S m) (v : TangentSpace J n) :
    (A.1 (Φ n) (mfderiv J P.IQ Φ n v) : E) =
      @id E (LieGroup.adjoint I G (κ n)⁻¹ (A.1 (S n) (mfderiv J P.IQ S n v))) +
        @id E (mfderiv J I (fun m => (κ n)⁻¹ * κ m) n v) := by
  have hA : ContMDiff (P.IQ.prod I) P.IQ ∞ (fun z : P.bundle.E × G => op z.2 • z.1) :=
    P.isSmooth.contMDiff_smul
  have hΦ : Φ n = op (κ n) • S n := heq.eq_of_nhds
  have hev : (fun z : P.bundle.E × G => op z.2 • z.1) ∘ (fun m => (S m, κ m)) =ᶠ[𝓝 n] Φ :=
    heq.symm
  have e1 := mfderiv_comp_apply_of_eq (g := fun z : P.bundle.E × G => op z.2 • z.1)
    (f := fun m => (S m, κ m)) n (hA.mdifferentiableAt (by simp)) (hS.prodMk hκ) rfl v
  rw [hev.mfderiv_eq, mfderiv_prodMk hS hκ] at e1
  have e2 := mfderiv_prod_eq_add_apply (I := P.IQ) (I' := I) (I'' := P.IQ)
    (f := fun z : P.bundle.E × G => op z.2 • z.1) (p := (S n, κ n))
    (v := ((mfderiv J P.IQ S n v : P.EQ), (mfderiv J I κ n v : E)))
    (hA.mdifferentiableAt (by simp))
  let L : P.EQ →L[ℝ] E := A.1 (op (κ n) • S n)
  have e3 : (mfderiv J P.IQ Φ n v : P.EQ) =
      (mfderiv P.IQ P.IQ (fun p : P.bundle.E => op (κ n) • p) (S n)
          (mfderiv J P.IQ S n v) : P.EQ) +
        (mfderiv I P.IQ (fun z : G => op z • S n) (κ n) (mfderiv J I κ n v) : P.EQ) :=
    e1.trans e2
  have t1 : L (mfderiv P.IQ P.IQ (fun p : P.bundle.E => op (κ n) • p) (S n)
      (mfderiv J P.IQ S n v) : P.EQ) =
      (LieGroup.adjoint I G (κ n)⁻¹ (A.1 (S n) (mfderiv J P.IQ S n v)) : E) :=
    A.2.equivariant (κ n) (S n) _
  have t2 : L (mfderiv I P.IQ (fun z : G => op z • S n) (κ n) (mfderiv J I κ n v) : P.EQ) =
      (mfderiv I I (fun z : G => (κ n)⁻¹ * z) (κ n) (mfderiv J I κ n v) : E) :=
    A.2.apply_mfderiv_orbit (S n) (κ n) (mfderiv J I κ n v)
  have e4 := mfderiv_comp_apply_of_eq (g := fun z : G => (κ n)⁻¹ * z) (f := κ) n
    ((contMDiff_mul_left (I := I) (n := ∞)).mdifferentiableAt (by simp)) hκ rfl v
  exact ((PrincipalBundle.form_apply_congr A.1 hΦ _).trans (congrArg L e3)).trans
    ((map_add L _ _).trans (congrArg₂ (· + ·) t1 (t2.trans e4.symm)))

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
/-- A connection reads a map that moves in the horizontal section `s` times `κ` as the
logarithmic derivative of `κ`. -/
theorem IsHorizontalSection.apply_mfderiv (hs : P.IsHorizontalSection A U s)
    {Φ : N → P.bundle.E} {f : N → P.surface.carrier} {κ : N → G} {n : N}
    (hκ : MDifferentiableAt J I κ n) (hf : MDifferentiableAt J (𝓡 2) f n) (hU : f n ∈ U)
    (heq : Φ =ᶠ[𝓝 n] fun m => op (κ m) • s (f m)) (v : TangentSpace J n) :
    (A.1 (Φ n) (mfderiv J P.IQ Φ n v) : E) = mfderiv J I (fun m => (κ n)⁻¹ * κ m) n v := by
  have hsd : MDifferentiableAt (𝓡 2) P.IQ s (f n) :=
    (hs.2.1.contMDiffAt (hs.1.mem_nhds hU)).mdifferentiableAt (by simp)
  refine (connection_mfderiv_smul A hκ (hsd.comp n hf) heq v).trans ?_
  rw [Function.comp_apply, mfderiv_comp_apply_of_eq (g := s) (f := f) n hsd hf rfl v,
    hs.2.2.2 _ hU, map_zero]
  exact zero_add _

end Moved

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
/-- The group coordinate over a smooth section is smooth. -/
theorem IsHorizontalSection.exists_coordinate (hs : P.IsHorizontalSection A U s) :
    ∃ κ : P.bundle.E → G, ContMDiffOn P.IQ I ∞ κ (P.bundle.proj ⁻¹' U) ∧
      ∀ p, P.bundle.proj p ∈ U → op (κ p) • s (P.bundle.proj p) = p := by
  classical
  let κ : P.bundle.E → G := fun p => if h : P.bundle.proj p ∈ U then
    (P.bundle.exists_smul_eq (p := s (P.bundle.proj p)) (q := p) (hs.2.2.1 _ h)).choose else 1
  have hκ : ∀ p, P.bundle.proj p ∈ U → op (κ p) • s (P.bundle.proj p) = p := fun p hp => by
    simp only [κ, dif_pos hp]
    exact (P.bundle.exists_smul_eq (p := s (P.bundle.proj p)) (q := p)
      (hs.2.2.1 _ hp)).choose_spec
  refine ⟨κ, fun p hp => ContMDiffAt.contMDiffWithinAt ?_, hκ⟩
  obtain ⟨e, hpe, he, hesm, -⟩ := P.isSmooth.exists_trivialization (P.bundle.proj p)
  have hπ : ContMDiff P.IQ (𝓡 2) ∞ P.bundle.proj := P.isSmooth.contMDiff_proj
  have hV : IsOpen (P.bundle.proj ⁻¹' (U ∩ e.baseSet)) :=
    (hs.1.inter e.open_baseSet).preimage hπ.continuous
  have hmem : ∀ x ∈ P.bundle.proj ⁻¹' (U ∩ e.baseSet),
      x ∈ e.source ∧ s (P.bundle.proj x) ∈ e.source := fun x hx =>
    ⟨e.mem_source.2 hx.2, e.mem_source.2 (by rw [hs.2.2.1 _ hx.1]; exact hx.2)⟩
  have hsm : ContMDiffOn P.IQ I ∞
      (fun x => (e (s (P.bundle.proj x))).2⁻¹ * (e x).2) (P.bundle.proj ⁻¹' (U ∩ e.baseSet)) :=
    (((contMDiff_snd.comp_contMDiffOn hesm).comp
      (hs.2.1.comp hπ.contMDiffOn fun x hx => hx.1) fun x hx => (hmem x hx).2).inv).mul
      ((contMDiff_snd.comp_contMDiffOn hesm).mono fun x hx => (hmem x hx).1)
  refine (hsm.congr fun x hx => ?_).contMDiffAt (hV.mem_nhds ⟨hp, hpe⟩)
  have h1 := he _ (hmem x hx).2 (κ x)
  rw [hκ x hx.1] at h1
  rw [h1, inv_mul_cancel_left]

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- Every point has a coordinate over chosen points, and it commutes with the action. -/
theorem exists_fibreCoordinate (hq : ∀ x, P.bundle.proj (q x) = x) :
    ∃ c : P.bundle.E → G, (∀ p, op (c p) • q (P.bundle.proj p) = p) ∧
      ∀ g p, c (op g • p) = c p * g := by
  choose c hc using fun p : P.bundle.E =>
    P.bundle.exists_smul_eq (p := q (P.bundle.proj p)) (q := p) (hq _)
  refine ⟨c, hc, fun g p => P.bundle.smul_left_injective (q (P.bundle.proj p)) ?_⟩
  have h1 := hc (op g • p)
  rw [P.bundle.proj_smul] at h1
  show op (c (op g • p)) • q _ = op (c p * g) • q _
  rw [h1, op_mul, mul_smul, hc]

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- A gauge transformation has a coordinate over chosen points. -/
theorem exists_gaugeCoord (q : P.surface.carrier → P.bundle.E) (φ : P.Gauge) :
    ∃ k : P.surface.carrier → G, ∀ y, φ.toDiffeomorph (q y) = op (k y) • q y := by
  choose k hk using fun y => P.bundle.exists_smul_eq (p := q y) (q := φ.toDiffeomorph (q y))
    (by rw [φ.proj_apply])
  exact ⟨k, fun y => (hk y).symm⟩

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
/-- The pullback by a gauge transformation changes the transport by its coordinate. -/
theorem IsFlatTransport.pullback (hτ : P.IsFlatTransport A q τ) {φ : P.Gauge}
    (h : P.IsPullback φ A' A) {k : P.surface.carrier → G}
    (hk : ∀ y, φ.toDiffeomorph (q y) = op (k y) • q y) :
    P.IsFlatTransport A' q (τ.gauge k) := by
  intro V s' hs' g hg
  have hφ : ContMDiff P.IQ P.IQ ∞ (φ.toDiffeomorph : P.bundle.E → P.bundle.E) :=
    φ.toDiffeomorph.contMDiff
  have hφs : P.IsHorizontalSection A V fun y => φ.toDiffeomorph (s' y) := by
    refine ⟨hs'.1, hφ.comp_contMDiffOn hs'.2.1,
      fun y hy => (φ.proj_apply _).trans (hs'.2.2.1 y hy), fun y hy v => ?_⟩
    have e := mfderiv_comp_apply_of_eq (g := (φ.toDiffeomorph : P.bundle.E → P.bundle.E))
      (f := s') y (hφ.mdifferentiableAt (by simp))
      ((hs'.2.1.contMDiffAt (hs'.1.mem_nhds hy)).mdifferentiableAt (by simp)) rfl v
    refine (congrArg (A.1 (φ.toDiffeomorph (s' y))) e).trans ?_
    have e' := congrArg (fun Θ => Θ (s' y) (mfderiv (𝓡 2) P.IQ s' y v)) h
    exact e'.symm.trans (hs'.2.2.2 y hy v)
  intro a b γ hγ
  rw [PathTransport.gauge_toFun, hτ hφs (fun y => k y * g y) (fun y hy => by
    rw [op_mul, mul_smul, ← hk, ← φ.map_smul, hg y hy]) γ hγ]
  group

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
/-- Another choice of the points over which a transport is read changes it by their coordinate. -/
theorem IsFlatTransport.change (hτ : P.IsFlatTransport A q τ)
    {q' : P.surface.carrier → P.bundle.E} {h : P.surface.carrier → G}
    (hh : ∀ y, q' y = op (h y) • q y) : P.IsFlatTransport A q' (τ.gauge h) := by
  intro V s' hs' g hg a b γ hγ
  rw [PathTransport.gauge_toFun, hτ hs' (fun y => h y * g y) (fun y hy => by
    rw [op_mul, mul_smul, ← hh, hg y hy]) γ hγ]
  group

section Build

variable (hq : ∀ x, P.bundle.proj (q x) = x) {c : P.bundle.E → G}
  (hc : ∀ p, op (c p) • q (P.bundle.proj p) = p) (hcg : ∀ g p, c (op g • p) = c p * g)

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
include hq hc in
/-- The map with coordinate `k` is smooth and pulls `A` back to `A'` when `k` carries the
transport of `A` to that of `A'`. -/
theorem contMDiff_coordMap_and_pullback {k : P.surface.carrier → G}
    (hτ : P.IsFlatTransport A q τ) (hτ' : P.IsFlatTransport A' q τ')
    (hloc : ∀ x, ∃ U s, x ∈ U ∧ P.IsHorizontalSection A U s)
    (hloc' : ∀ x, ∃ U s, x ∈ U ∧ P.IsHorizontalSection A' U s) (hk : τ.gauge k = τ') :
    let F : P.bundle.E → P.bundle.E := fun p => op (k (P.bundle.proj p) * c p) • q (P.bundle.proj p)
    ContMDiff P.IQ P.IQ ∞ F ∧
      ∀ p v, A'.1 p v = A.1 (F p) (mfderiv P.IQ P.IQ F p v) := by
  intro F
  have : LocallyPathConnectedSpace P.surface.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) P.surface.carrier
  suffices h : ∀ p, ContMDiffAt P.IQ P.IQ ∞ F p ∧
      ∀ v, A'.1 p v = A.1 (F p) (mfderiv P.IQ P.IQ F p v) from
    ⟨fun p => (h p).1, fun p => (h p).2⟩
  intro p
  obtain ⟨U, s, hyU, hs⟩ := hloc (P.bundle.proj p)
  obtain ⟨U', s', hyU', hs'⟩ := hloc' (P.bundle.proj p)
  obtain ⟨g, hg⟩ := exists_coord hq hs.2.2.1
  obtain ⟨g', hg'⟩ := exists_coord hq hs'.2.2.1
  obtain ⟨κ, hκs, hκ⟩ := hs'.exists_coordinate
  set W := pathComponentIn (U ∩ U') (P.bundle.proj p) with hW
  have hWo : IsOpen W := (hs.1.inter hs'.1).pathComponentIn _
  have hyW : P.bundle.proj p ∈ W := mem_pathComponentIn_self ⟨hyU, hyU'⟩
  have hWU : W ⊆ U ∩ U' := pathComponentIn_subset
  have hpot : τ'.IsPotentialOn W fun y => (g y)⁻¹ * k y := fun a b γ hγ => by
    rw [← hk, PathTransport.gauge_toFun, hτ hs g hg γ fun t => (hWU (hγ t)).1]
    group
  obtain ⟨d, hd⟩ := hpot.exists_const_mul ((hτ' hs' g' hg').mono fun y hy => (hWU hy).2)
    (isPathConnected_pathComponentIn ⟨hyU, hyU'⟩)
  have hπ : ContMDiff P.IQ (𝓡 2) ∞ P.bundle.proj := P.isSmooth.contMDiff_proj
  have hV : P.bundle.proj ⁻¹' W ∈ 𝓝 p := (hWo.preimage hπ.continuous).mem_nhds hyW
  have hF : ∀ x ∈ P.bundle.proj ⁻¹' W, F x = op (d⁻¹ * κ x) • s (P.bundle.proj x) := by
    intro x hx
    have hc' : c x = g' (P.bundle.proj x) * κ x := P.bundle.smul_left_injective
      (q (P.bundle.proj x)) (by
        show op (c x) • q (P.bundle.proj x) = op (g' (P.bundle.proj x) * κ x) • q (P.bundle.proj x)
        rw [hc, op_mul, mul_smul, hg' _ (hWU hx).2, hκ x (hWU hx).2])
    have e : k (P.bundle.proj x) * g' (P.bundle.proj x) = g (P.bundle.proj x) * d⁻¹ := by
      have h1 := congrArg (·⁻¹) (hd _ hx)
      simp only [inv_inv, mul_inv_rev] at h1
      rw [h1]
      group
    show op (k (P.bundle.proj x) * c x) • q (P.bundle.proj x) = _
    rw [hc', ← mul_assoc, e, mul_assoc, op_mul, mul_smul, hg _ (hWU hx).1]
  have hκd : ContMDiffAt P.IQ I ∞ κ p :=
    hκs.contMDiffAt ((hs'.1.preimage hπ.continuous).mem_nhds hyU')
  have hdκ : ContMDiffAt P.IQ I ∞ (fun x => d⁻¹ * κ x) p := contMDiffAt_const.mul hκd
  have hev : F =ᶠ[𝓝 p] fun x => op (d⁻¹ * κ x) • s (P.bundle.proj x) :=
    eventually_of_mem hV hF
  refine ⟨ContMDiffAt.congr_of_eventuallyEq ?_ hev, fun v => ?_⟩
  · exact P.isSmooth.contMDiff_smul.contMDiffAt.comp p
      (f := fun x => (s (P.bundle.proj x), d⁻¹ * κ x))
      (((hs.2.1.contMDiffAt (hs.1.mem_nhds hyU)).comp p hπ.contMDiffAt).prodMk hdκ)
  · have e1 := hs.apply_mfderiv (J := P.IQ) (f := P.bundle.proj) (hdκ.mdifferentiableAt (by simp))
      (hπ.mdifferentiableAt (by simp)) hyU hev v
    have e2 := hs'.apply_mfderiv (J := P.IQ) (Φ := id) (f := P.bundle.proj)
      (hκd.mdifferentiableAt (by simp)) (hπ.mdifferentiableAt (by simp)) hyU'
      (eventually_of_mem hV fun x hx => (hκ x (hWU hx).2).symm) v
    rw [mfderiv_id] at e2
    rw [show (fun m => (d⁻¹ * κ p)⁻¹ * (d⁻¹ * κ m)) = fun m => (κ p)⁻¹ * κ m from
      funext fun m => by group] at e1
    exact e2.trans e1.symm

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
include hq hc hcg in
/-- The coordinate maps of inverse functions are inverse. -/
theorem coordMap_coordMap {k k' : P.surface.carrier → G} (hk : ∀ y, k y * k' y = 1)
    (p : P.bundle.E) :
    op (k (P.bundle.proj p) * c (op (k' (P.bundle.proj p) * c p) • q (P.bundle.proj p))) •
      q (P.bundle.proj p) = p := by
  have h1 : c (q (P.bundle.proj p)) = 1 := P.bundle.smul_left_injective (q (P.bundle.proj p)) (by
    have := hc (q (P.bundle.proj p))
    rw [hq] at this
    simpa using this)
  rw [hcg, h1, one_mul, ← mul_assoc, hk, one_mul, hc]

end Build

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
/-- A function that carries the transport of `A` to that of `A'` is the coordinate of a gauge
transformation pulling `A` back to `A'`. -/
theorem exists_isPullback_of_gauge_eq (hq : ∀ x, P.bundle.proj (q x) = x)
    (hτ : P.IsFlatTransport A q τ) (hτ' : P.IsFlatTransport A' q τ')
    (hloc : ∀ x, ∃ U s, x ∈ U ∧ P.IsHorizontalSection A U s)
    (hloc' : ∀ x, ∃ U s, x ∈ U ∧ P.IsHorizontalSection A' U s) {k : P.surface.carrier → G}
    (hk : τ.gauge k = τ') :
    ∃ φ : P.Gauge, P.IsPullback φ A' A ∧ ∀ y, φ.toDiffeomorph (q y) = op (k y) • q y := by
  obtain ⟨c, hc, hcg⟩ := exists_fibreCoordinate hq
  have hk' : τ'.gauge (fun y => (k y)⁻¹) = τ := by
    rw [← hk, PathTransport.gauge_gauge, show (fun y => k y * (k y)⁻¹) = fun _ => (1 : G) from
      funext fun y => mul_inv_cancel _, PathTransport.gauge_one]
  have h1 := contMDiff_coordMap_and_pullback hq hc hτ hτ' hloc hloc' hk
  have h2 := contMDiff_coordMap_and_pullback hq hc hτ' hτ hloc' hloc hk'
  let F : (P.surface.carrier → G) → P.bundle.E → P.bundle.E := fun k p =>
    op (k (P.bundle.proj p) * c p) • q (P.bundle.proj p)
  have hπ : ∀ k p, P.bundle.proj (F k p) = P.bundle.proj p := fun k p =>
    (P.bundle.proj_smul _ _).trans (hq _)
  have hinv : ∀ k k' : P.surface.carrier → G, (∀ y, k y * k' y = 1) → ∀ p, F k (F k' p) = p :=
    fun k k' h p => by
      show op (k (P.bundle.proj (F k' p)) * c (F k' p)) • q (P.bundle.proj (F k' p)) = p
      rw [hπ]
      exact coordMap_coordMap hq hc hcg h p
  let d : P.bundle.E ≃ₘ⟮P.IQ, P.IQ⟯ P.bundle.E :=
    { toFun := F k
      invFun := F fun y => (k y)⁻¹
      left_inv := hinv _ _ fun y => inv_mul_cancel _
      right_inv := hinv _ _ fun y => mul_inv_cancel _
      contMDiff_toFun := h1.1
      contMDiff_invFun := h2.1 }
  refine ⟨⟨d, hπ k, fun g p => ?_⟩, ?_, fun y => ?_⟩
  · show F k (op g • p) = op g • F k p
    simp only [F, hcg, P.bundle.proj_smul, op_mul, mul_smul]
  · exact funext fun p => ContinuousLinearMap.ext fun v => h1.2 p v
  · show F k (q y) = _
    have h0 : c (q y) = 1 := P.bundle.smul_left_injective (q y) (by
      have := hc (q y)
      rw [hq] at this
      simpa using this)
    simp only [F, hq, h0, mul_one]

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
/-- Connections with conjugate holonomies at a point of each component are gauge equivalent. -/
theorem exists_isPullback_of_conj (hq : ∀ x, P.bundle.proj (q x) = x)
    (hτ : P.IsFlatTransport A q τ) (hτ' : P.IsFlatTransport A' q τ')
    (hloc : ∀ x, ∃ U s, x ∈ U ∧ P.IsHorizontalSection A U s)
    (hloc' : ∀ x, ∃ U s, x ∈ U ∧ P.IsHorizontalSection A' U s)
    (h : ∀ x, ∃ b, Joined b x ∧ ∃ k, ∀ p : Path b b, k⁻¹ * τ.toFun p * k = τ'.toFun p) :
    ∃ φ : P.Gauge, P.IsPullback φ A' A := by
  obtain ⟨k, hk⟩ := PathTransport.exists_gauge_eq_of_conj τ τ' h
  obtain ⟨φ, hφ, -⟩ := exists_isPullback_of_gauge_eq hq hτ hτ' hloc hloc' hk
  exact ⟨φ, hφ⟩

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
/-- Connections are gauge equivalent exactly when their transports are. -/
theorem exists_isPullback_iff (hq : ∀ x, P.bundle.proj (q x) = x)
    (hτ : P.IsFlatTransport A q τ) (hτ' : P.IsFlatTransport A' q τ')
    (hloc : ∀ x, ∃ U s, x ∈ U ∧ P.IsHorizontalSection A U s)
    (hloc' : ∀ x, ∃ U s, x ∈ U ∧ P.IsHorizontalSection A' U s) :
    (∃ φ : P.Gauge, P.IsPullback φ A' A) ↔ ∃ k, τ.gauge k = τ' := by
  refine ⟨fun ⟨φ, hφ⟩ => ?_, fun ⟨k, hk⟩ => ?_⟩
  · obtain ⟨k, hk⟩ := exists_gaugeCoord q φ
    exact ⟨k, (hτ.pullback hφ hk).unique hτ' hq hloc'⟩
  · obtain ⟨φ, hφ, -⟩ := exists_isPullback_of_gauge_eq hq hτ hτ' hloc hloc' hk
    exact ⟨φ, hφ⟩

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- A gauge transformation is determined by its coordinate over chosen points. -/
theorem gauge_apply_eq (hq : ∀ x, P.bundle.proj (q x) = x) {φ ψ : P.Gauge}
    (h : ∀ y, φ.toDiffeomorph (q y) = ψ.toDiffeomorph (q y)) (p : P.bundle.E) :
    φ.toDiffeomorph p = ψ.toDiffeomorph p := by
  obtain ⟨g, hg⟩ := P.bundle.exists_smul_eq (p := q (P.bundle.proj p)) (q := p) (hq _)
  rw [← hg, φ.map_smul, ψ.map_smul, h]

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
/-- A gauge transformation fixes a connection exactly when its coordinate fixes the transport. -/
theorem isPullback_self_iff (hq : ∀ x, P.bundle.proj (q x) = x) (hτ : P.IsFlatTransport A q τ)
    (hloc : ∀ x, ∃ U s, x ∈ U ∧ P.IsHorizontalSection A U s) {φ : P.Gauge}
    {k : P.surface.carrier → G} (hk : ∀ y, φ.toDiffeomorph (q y) = op (k y) • q y) :
    P.IsPullback φ A A ↔ τ.gauge k = τ := by
  refine ⟨fun h => (hτ.pullback h hk).unique hτ hq hloc, fun h => ?_⟩
  obtain ⟨ψ, hψ, hψk⟩ := exists_isPullback_of_gauge_eq hq hτ hτ hloc hloc h
  have e : φ = ψ := by
    obtain ⟨d, h1, h2⟩ := φ
    obtain ⟨d', h1', h2'⟩ := ψ
    obtain rfl : d = d' :=
      Diffeomorph.ext fun p => gauge_apply_eq hq (φ := ⟨d, h1, h2⟩) (ψ := ⟨d', h1', h2'⟩)
        (fun y => (hk y).trans (hψk y).symm) p
    rfl
  rw [e]
  exact hψ

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
/-- The stabiliser is the group of locally constant central gauge transformations exactly when
the centraliser of every holonomy is the centre of the group. -/
theorem stabiliser_eq_central_iff (hq : ∀ x, P.bundle.proj (q x) = x)
    (hτ : P.IsFlatTransport A q τ) (hloc : ∀ x, ∃ U s, x ∈ U ∧ P.IsHorizontalSection A U s) :
    (∀ φ, P.IsPullback φ A A ↔ P.IsLocallyConstantCentral φ) ↔
      ∀ x, Subgroup.centralizer (Set.range (τ.loopHom x)) = Subgroup.center G := by
  have : LocallyPathConnectedSpace P.surface.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) P.surface.carrier
  refine ⟨fun h x => le_antisymm (fun k hk => ?_) (Subgroup.center_le_centralizer _),
    fun h φ => ⟨fun hφ => ?_, ?_⟩⟩
  · obtain ⟨l, hl, hlx⟩ := τ.exists_gauge_self_apply_eq hk
    obtain ⟨φ, hφ, hφl⟩ := exists_isPullback_of_gauge_eq hq hτ hτ hloc hloc hl
    obtain ⟨c, hc, hcφ⟩ := (h φ).1 hφ
    have e : l x = c x := P.bundle.smul_left_injective (q x)
      (by simpa [hq] using (hφl x).symm.trans (hcφ (q x)))
    rw [← hlx, e]
    exact hc x
  · obtain ⟨k, hk⟩ := exists_gaugeCoord q φ
    have hkτ := (isPullback_self_iff hq hτ hloc hk).1 hφ
    have hcen : ∀ x, k x ∈ Subgroup.center G := fun x => by
      rw [← h x, Subgroup.mem_centralizer_iff]
      intro g hg
      obtain ⟨p, rfl⟩ := PathTransport.mem_range_loopHom.1 hg
      have e : (k x)⁻¹ * τ.toFun p * k x = τ.toFun p := congrArg (fun σ => σ.toFun p) hkτ
      rw [mul_assoc, inv_mul_eq_iff_eq_mul] at e
      exact e
    have hl : IsLocallyConstant k := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
      filter_upwards [(isOpen_univ.pathComponentIn x).mem_nhds
        (mem_pathComponentIn_self (mem_univ x))] with y hy
      exact (PathTransport.apply_eq_of_gauge_eq hkτ (hcen x) (JoinedIn.joined hy).somePath).symm
    refine ⟨⟨k, hl⟩, hcen, fun p => ?_⟩
    obtain ⟨g, hg⟩ := P.bundle.exists_smul_eq (p := q (P.bundle.proj p)) (q := p) (hq _)
    show _ = op (k (P.bundle.proj p)) • p
    conv_rhs => arg 2; rw [← hg]
    conv_lhs => rw [← hg]
    rw [φ.map_smul, hk, smul_smul, smul_smul, ← op_mul, ← op_mul,
      Subgroup.mem_center_iff.1 (hcen _)]
  · rintro ⟨c, hc, hcφ⟩
    refine (isPullback_self_iff hq hτ hloc (k := c) fun y => by rw [hcφ, hq]).2
      (PathTransport.ext' fun {a b} γ => ?_)
    have e : c b = c a := by
      have := (c.isLocallyConstant.comp_continuous γ.continuous).apply_eq_of_preconnectedSpace 1 0
      simpa using this
    rw [PathTransport.gauge_toFun, e, mul_assoc, Subgroup.mem_center_iff.1 (hc a),
      ← mul_assoc, inv_mul_cancel, one_mul]

end ChernSimons.SurfaceBundle
