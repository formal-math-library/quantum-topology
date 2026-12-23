/-
Tangles that reach a coloured point through fewer strands vanish.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.SlidingLinks
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.BigRings
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.RingExchange
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.SplitMaps

/-!
# Narrow tangles vanish

A tangle of the cylinder over a surface starts at a row of strands in a disc and ends at a coloured
point in the same disc.  It stays off the boundary of the disc, so rings over this circle slide
along it.  At the coloured point such a ring acts by the scalar of the colour.  At the row of
strands a polynomial in the ring vanishes, whose roots are the scalars of the numbers up to that of
the strands.  So the tangle acts by zero if the row has fewer strands than the colour says.

## Main results

* `FurtherTheorems.GraphLikeBasis.mk_rings_eq_pow`: the skeins of rings round a marked point.
* `FurtherTheorems.GraphLikeBasis.toState_comp_rings`: rings round a coloured point.
* `FurtherTheorems.GraphLikeBasis.sum_rings_strands_eq_zero`: weighted rings round a row of strands.
* `FurtherTheorems.GraphLikeBasis.toState_comp_throughMap_eq_zero`: narrow tangles vanish.
-/

open BordismB hiding cylinder
open Function Manifold Metric Set WRT
open Canon.Skein.Encircling (rootPoly)
open FurtherNotions.MarkedPoints
open FurtherNotions.PointAction
open FurtherNotions.QuantumAction (cylinder squeeze)
open QuantumRep (peripheralValue punctured shadow)
open Skein (FramedLink SkeinAlgebra SkeinModule thickenedOrientation)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

section Rings

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] (o : Manifold.Orientation (𝓡 2) X) (A : ℂˣ)

/-- **Rings round a marked point** have the class of a power of the small loop. -/
theorem mk_rings_eq_pow {g : ℕ} (hX : Surface.IsOfType X g 0 0) {M : Set X} (hM : M.Finite) {x : X}
    {e : ℂ → X} (h : IsPointDisc M x e) {r : ℝ} (hr : 0 < r) {T : Finset ℝ}
    (hT : (T : Set ℝ).Pairwise fun s t => 2 * r < |s - t|)
    {L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured M × ℝ)}
    (hL : shadow L = (e '' sphere 0 1) ×ˢ ⋃ t ∈ T, Icc (t - r) (t + r)) :
    SkeinModule.mk (thickenedOrientation (o.restrictOpens (punctured M))) ℂ A L =
      pointClass o A M x ^ T.card := by
  classical
  set C : Set (punctured M) := Subtype.val ⁻¹' (e '' sphere 0 1) with hC
  have hCp : ∀ Y : Set ℝ, Prod.map Subtype.val id '' (C ×ˢ Y) = (e '' sphere 0 1) ×ˢ Y :=
    fun Y => by rw [prodMap_image_prod, image_id, h.image_preimage]
  have hCc : IsClosed C := ((isCompact_sphere _ _).image_of_continuousOn
    (h.continuousOn.mono sphere_subset_closedBall)).isClosed.preimage continuous_subtype_val
  replace hL : (L : Set (punctured M × ℝ)) = C ×ˢ ⋃ t ∈ T, Icc (t - r) (t + r) :=
    (Subtype.val_injective.prodMap injective_id).image_injective (hL.trans (hCp _).symm)
  induction T using Finset.induction_on_max generalizing L with
  | empty =>
    rw [show L = ∅ from FramedLink.ext (by simp [hL]), Finset.card_empty, pow_zero]
    rfl
  | insert a s ha ih =>
    have hna : a ∉ s := fun h => (ha a h).false
    rw [Finset.set_biUnion_insert, prod_union] at hL
    have habove : ∀ y ∈ C ×ˢ Icc (a - r) (a + r), ∀ z ∈ C ×ˢ ⋃ t ∈ s, Icc (t - r) (t + r),
        y.1 = z.1 → z.2 < y.2 := by
      rintro y ⟨-, hy⟩ z ⟨-, hz⟩ -
      obtain ⟨t, ht, hz⟩ := mem_iUnion₂.1 hz
      have h1 : 2 * r < |a - t| := hT (by simp) (by simp [ht]) (ha t ht).ne'
      rw [abs_of_pos (sub_pos.2 (ha t ht))] at h1
      linarith [hy.1, hz.2]
    have hd := disjoint_left.2 fun q hq hq' => lt_irrefl _ (habove q hq q hq' rfl)
    have hc₁ : IsClosed (C ×ˢ Icc (a - r) (a + r)) := hCc.prod isClosed_Icc
    have hc₂ : IsClosed (C ×ˢ ⋃ t ∈ s, Icc (t - r) (t + r)) :=
      hCc.prod (isClosed_biUnion_finset fun t _ => isClosed_Icc)
    obtain ⟨K₁, hK₁⟩ := exists_coe_eq_of_coe_eq_union L hc₂ hc₁ hd.symm (hL.trans (union_comm _ _))
    obtain ⟨K₂, hK₂⟩ := exists_coe_eq_of_coe_eq_union L hc₁ hc₂ hd hL
    obtain ⟨K', hK', hKK⟩ := exists_mk_eq_of_lt (o.restrictOpens (punctured M)) A
      (by linarith : a - r < a + r) hK₁
    rw [← SkeinAlgebra.mk_mul_mk_of_above _ ℂ A (L₁ := K₁) (L₂ := K₂) (U := L)
      (by rw [hK₁, hK₂]; exact habove) (by rw [hK₁, hK₂]; exact hL), ← hKK,
      mk_eq_pointClass o A hX hM h (by rw [shadow, hK', hCp]),
      ih (hT.mono (by simp)) hK₂, Finset.card_insert_of_notMem hna, pow_succ']

end Rings

variable {S : ExtendedSurface} {P Q : BandedPoints S} {p : ℕ} {A : ℂˣ}

/-- Rings round the interval of a banded point, as skeins of the surface without the centres of the
intervals. -/
theorem offEquiv_rings [ConnectedSpace S.surface.carrier] {i : Fin P.count}
    {d : ℂ → S.surface.carrier} (hd : ContinuousOn d (closedBall 0 1))
    (hdi : InjOn d (closedBall 0 1)) (hx : P.interval i 0 ∈ d '' ball 0 1)
    (hM : d '' closedBall 0 1 ∩ markedPoints P = {P.interval i 0}) {r : ℝ} (hr : 0 < r)
    {T : Finset ℝ} (hT : (T : Set ℝ).Pairwise fun s t => 2 * r < |s - t|)
    {L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (intervalSet P) × ℝ)}
    (hL : shadow L = (d '' sphere 0 1) ×ˢ ⋃ t ∈ T, Icc (t - r) (t + r)) :
    offEquiv P A (SkeinModule.mk (offOrientation P) ℂ A L) =
      pointClass S.surface.orientation A (markedPoints P) (P.interval i 0) ^ T.card := by
  obtain ⟨g, hS⟩ := exists_isOfType S.surface
  obtain ⟨e, he, hed⟩ := exists_isPointDisc hd hdi hx
    (by rwa [(finite_markedPoints P).isClosed.closure_eq])
  obtain ⟨hι, hιi, hιo⟩ := offInclusion_embedding P
  rw [← mk_rings_eq_pow _ A hS (finite_markedPoints P) he hr hT (L := L.map (offInclusion P))]
  · exact SkeinModule.map_mk hι hιi hιo L
  · rw [hed, ← hL, shadow, shadow, FramedLink.coe_map hι hιi hιo L, image_image]
    rfl

/-- **Rings round a coloured point** act by a power of the scalar of the colour. -/
theorem toState_comp_rings [ConnectedSpace S.surface.carrier] (hp : 3 ≤ p) (hA : orderOf A = 2 * p)
    (hA' : IsPrimitiveRoot (A : ℂ) (2 * p)) {i : Fin P.count} (hi : p = 4 → P.colour i ≤ 1)
    {d : ℂ → S.surface.carrier} (hd : ContinuousOn d (closedBall 0 1))
    (hdi : InjOn d (closedBall 0 1)) (hx : P.interval i 0 ∈ d '' ball 0 1)
    (hM : d '' closedBall 0 1 ∩ markedPoints P = {P.interval i 0}) {r : ℝ} (hr : 0 < r)
    {T : Finset ℝ} (hT : (T : Set ℝ).Pairwise fun s t => 2 * r < |s - t|)
    {L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (intervalSet P) × ℝ)}
    (hL : shadow L = (d '' sphere 0 1) ×ˢ ⋃ t ∈ T, Icc (t - r) (t + r))
    {W : Set (cylinder S).toBordismB.carrier} (hW : IsThrough P P (cylinder S).toBordismB W)
    (hWL : W = squeeze S.surface '' shadow L ∪ P.strands) :
    toState p A P ∘ₗ throughMap hp hA' hW =
      peripheralValue (A : ℂ) (P.colour i) ^ T.card • toState p A P := by
  obtain ⟨g, hS⟩ := exists_isOfType S.surface
  have hpow : ∀ (x : SkeinAlgebra (S.surface.orientation.restrictOpens (punctured (markedPoints P)))
      ℂ A) (k : ℕ), markedMap P hp hA (x ^ k) = markedMap P hp hA x ^ k := fun x k => by
    induction k with
    | zero => rw [pow_zero, pow_zero, markedMap_one]
    | succ k ih => rw [pow_succ, pow_succ, markedMap_mul, ih]
  have h : squeeze S.surface '' shadow L = offSqueeze P '' L := image_image ..
  rw [h] at hWL
  subst hWL
  refine (toState_comp_throughMap hp hA hA' L hW).trans ?_
  rw [← markedMap_offEquiv, offEquiv_rings hd hdi hx hM hr hT hL, hpow,
    markedMap_pointClass hp hA hS i hi, smul_pow, one_pow]
  rfl

/-- The ellipse is a diffeomorphism of planes. -/
theorem isLocalDiffeomorph_ellipse : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ ellipse := by
  let f : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := ellipse
      map_add' := fun z w => by
        ext k
        fin_cases k <;> simp [ellipse] <;> ring
      map_smul' := fun c z => by
        ext k
        fin_cases k <;> simp [ellipse] <;> ring }
  exact (f.linearEquivOfInjective injective_ellipse
    (by simp)).toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph

/-- **Weighted rings round a single row of strands vanish**, if the polynomial of the row divides
the weights and these vanish at the value of a trivial loop. -/
theorem sum_rings_strands_eq_zero [ConnectedSpace S.surface.carrier] (hp : 3 ≤ p)
    (hA : orderOf A = 2 * p) (hA' : IsPrimitiveRoot (A : ℂ) (2 * p)) (hQ : Q.count = 1)
    {j : Fin Q.count} (hj : Q.colour j ∈ theoryColours p) {q : Polynomial ℂ}
    (hq : rootPoly A (Q.colour j) ∣ q) (hq0 : q.eval (-((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) = 0)
    {r : ℝ} (hr : 0 < r) {T : ℕ → Finset ℝ} (hT : ∀ k ≤ q.natDegree, (T k).card = k ∧
      ((T k : Set ℝ).Pairwise fun s t => 2 * r < |s - t|) ∧ ∀ t ∈ T k, |t| + r ≤ 1)
    {d : ℂ → S.surface.carrier} (hd : ContinuousOn d (closedBall 0 1))
    (hdi : InjOn d (closedBall 0 1)) (hx : Q.interval j 0 ∈ d '' ball 0 1)
    {L : ℕ → FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (intervalSet Q) × ℝ)}
    (hL : ∀ k ≤ q.natDegree,
      shadow (L k) = (d '' sphere 0 1) ×ˢ ⋃ t ∈ T k, Icc (t - r) (t + r))
    {W : ℕ → Set (cylinder S).toBordismB.carrier}
    (hW : ∀ k, IsThrough Q Q (cylinder S).toBordismB (W k))
    (hWL : ∀ k, W k = squeeze S.surface '' shadow (L k) ∪ Q.strands) :
    ∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k • throughMap hp hA' (hW k) = 0 := by
  have hall : ∀ i, i = j := fun i => Fin.ext (by omega)
  obtain ⟨E, hEl, hEi, hEd, hEo, hE⟩ := exists_intervalCharts Q
  have hEll : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (E j ∘ ellipse) := fun z =>
    (isLocalDiffeomorph_ellipse z).comp _ _ (hEl j _)
  have hM : markedPoints Q = {Q.interval j 0} := by
    ext x
    exact ⟨fun ⟨i, hi⟩ => hall i ▸ hi.symm, fun h => ⟨j, h.symm⟩⟩
  have hE0 : (E j ∘ ellipse) 0 = Q.interval j 0 := by
    rw [← hE j 0 (by norm_num)]
    simp [ellipse]
  have hoff : Disjoint ((E j ∘ ellipse) '' sphere 0 1) (closure (intervalSet Q)) := by
    rw [(isClosed_intervalSet Q).closure_eq, disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ h
    obtain ⟨i, t, ht, h⟩ := (mem_intervalSet Q).1 h
    obtain rfl := hall i
    have h := hEi i ((hE i t ht).trans h)
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h
    simp only [ellipse, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have h2 := Complex.sq_norm z
    rw [mem_sphere_zero_iff_norm.1 hz, Complex.normSq_apply] at h2
    nlinarith [ht.1, ht.2]
  -- rings over an ellipse
  have hL' : ∀ k, ∃ L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (intervalSet Q) × ℝ),
      k ≤ q.natDegree →
        shadow L' = ((E j ∘ ellipse) '' sphere 0 1) ×ˢ ⋃ t ∈ T k, Icc (t - r) (t + r) := fun k => by
    by_cases hk : k ≤ q.natDegree
    · obtain ⟨L', hL'⟩ := exists_shadow_eq_rings (ι := Unit) (E := fun _ => E j ∘ ellipse)
        (fun _ => hEll) (fun _ => (hEi j).comp injective_ellipse) (fun a b h => (h rfl).elim)
        (M := intervalSet Q) (fun _ => hoff) hr (T := fun _ => T k) fun _ => (hT k hk).2.1
      exact ⟨L', fun _ => hL'.trans (iUnion_const _)⟩
    · exact ⟨∅, fun h => (hk h).elim⟩
  choose L' hL' using hL'
  have hcl : ∀ k ≤ q.natDegree, SkeinModule.mk (offOrientation Q) ℂ A (L k) =
      SkeinModule.mk (offOrientation Q) ℂ A (L' k) := fun k hk => by
    have hE0' : Q.interval j 0 ∈ (E j ∘ ellipse) '' ball 0 1 := ⟨0, mem_ball_self one_pos, hE0⟩
    have hin : ∀ {e : ℂ → S.surface.carrier}, Q.interval j 0 ∈ e '' ball 0 1 →
        e '' closedBall 0 1 ∩ markedPoints Q = {Q.interval j 0} := fun h => by
      rw [hM]
      exact inter_eq_right.2 (singleton_subset_iff.2 (image_mono ball_subset_closedBall h))
    exact (offEquiv Q A).injective ((offEquiv_rings hd hdi hx (hin hx) hr (hT k hk).2.1
      (hL k hk)).trans (offEquiv_rings hEll.contMDiff.continuous.continuousOn
        ((hEi j).comp injective_ellipse).injOn hE0' (hin hE0') hr (hT k hk).2.1 (hL' k hk)).symm)
  have hQs : ∀ w ∈ Q.strands, (cylinderDiffeomorph S.surface w).2 ∈ intervalSet Q := fun w hw =>
    cableSet_subset_intervalSet Q hw
  have h0 : 0 ∈ theoryColours p := by
    rw [theoryColours]
    split_ifs with h
    · rw [QuantumRep.mem_colours]
      obtain ⟨m, rfl⟩ := h
      omega
    · exact QuantumRep.mem_evenColours.2 ⟨Even.zero, by omega⟩
  obtain ⟨low, up, hlow, hup, -, h⟩ := exists_splitMaps hp hA' (fun i => (hEl i).contMDiff) hEi hEo
    hEd hE (q := q) (fun i => (hall i).symm ▸ hq)
    (fun i => (hall i).symm ▸ (theoryColours_spec hp hj h0 hA).2) hr (fun k hk => (hT k hk).1)
    (fun k hk => (hT k hk).2.1) fun k hk => (hT k hk).2.2
  have key := h ∅ (fun y hy => hy.elim) (isThrough_link (FramedLink.coe_map
    (FurtherNotions.QuantumAction.contMDiff_squeeze _) (FurtherNotions.QuantumAction.injective_squeeze _)
    (FurtherNotions.QuantumAction.preserves_squeeze _) ∅))
    (X := fun k => squeeze S.surface '' shadow (L' (k j)) ∪ Q.strands)
    (fun k => isThrough_link_union (isThrough_strands Q) hQs _) fun k hk => by
      have hU : ∀ f : Fin Q.count → Set (S.surface.carrier × ℝ), ⋃ i, f i = f j := fun f =>
        Subset.antisymm (iUnion_subset fun i => hall i ▸ Subset.rfl) (subset_iUnion f j)
      rw [hU, hL' _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 hk j)))]
      exact congrArg (squeeze S.surface '' · ∪ Q.strands) (empty_union _).symm
  refine (Finset.sum_nbij' (fun k _ => k) (fun k => k j) ?_ ?_ ?_ ?_ ?_).trans (key.trans ?_)
  · exact fun k hk => Fintype.mem_piFinset.2 fun _ => hk
  · exact fun k hk => Fintype.mem_piFinset.1 hk j
  · exact fun k _ => rfl
  · exact fun k _ => funext fun i => hall i ▸ rfl
  · intro k hk
    have h1 : ∏ _i : Fin Q.count, q.coeff k = q.coeff k := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hQ, pow_one]
    exact congrArg₂ (· • ·) h1.symm (throughMap_eq_of_mk_eq hp hA' (isThrough_strands Q) hQs
      (hcl k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))) (hW k) _ (hWL k) rfl)
  · exact Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun m' _ => by
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hq0, zero_mul]), zero_smul]

/-- The polynomial of a row of strands vanishes at most at the eigenvalues of a ring round it. -/
theorem eval_rootPoly_ne_zero_of_ne {K : Type*} [Field K] {A : Kˣ} {N : ℕ} {x : K}
    (h : ∀ k ≤ N, (Even k ↔ Even N) → x ≠ Canon.Skein.Encircling.loopEigen A k) :
    (rootPoly A N).eval x ≠ 0 := by
  induction N using Nat.twoStepInduction with
  | zero => simp [rootPoly]
  | one => simpa [rootPoly, sub_eq_zero] using h 1 le_rfl Iff.rfl
  | more N ih _ =>
    rw [rootPoly, Polynomial.eval_mul]
    refine mul_ne_zero ?_ (ih fun k hk he => h k (by omega) (he.trans ?_))
    · simpa [sub_eq_zero] using h (N + 2) le_rfl Iff.rfl
    · simp [Nat.even_add]

/-- **Narrow tangles vanish.**  A tangle of the cylinder over a surface starts at a single row of
strands in a disc and reaches the interval of a coloured point in this disc, without crossing the
boundary of the disc.  If the row has fewer strands than the colour of the point, the tangle acts by
zero on the space of the surface. -/
theorem toState_comp_throughMap_eq_zero [ConnectedSpace S.surface.carrier] (hp : 3 ≤ p)
    (hodd : Odd p) (hA : orderOf A = 2 * p) (hA' : IsPrimitiveRoot (A : ℂ) (2 * p))
    (hQ : Q.count = 1) {i : Fin P.count} {j : Fin Q.count} (hi : Even (P.colour i))
    (hip : P.colour i + 2 ≤ p) (hj : Even (Q.colour j)) (hji : Q.colour j < P.colour i)
    {d : ℂ → S.surface.carrier} (hd : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ d) (hdi : Injective d)
    (hdP : ∀ t ∈ Icc (-1 : ℝ) 1, P.interval i t ∈ d '' ball 0 1)
    (hdP' : ∀ k ≠ i, ∀ t ∈ Icc (-1 : ℝ) 1, P.interval k t ∉ d '' closedBall 0 1)
    (hdQ : ∀ t ∈ Icc (-1 : ℝ) 1, Q.interval j t ∈ d '' ball 0 1)
    {V : Set (cylinder S).toBordismB.carrier} (hV : IsThrough Q P (cylinder S).toBordismB V)
    (hVd : ∀ w ∈ V, (cylinderDiffeomorph S.surface w).2 ∉ d '' sphere 0 1) :
    toState p A P ∘ₗ throughMap hp hA' hV = 0 := by
  have hall : ∀ i, i = j := fun i => Fin.ext (by omega)
  obtain ⟨q, hqd⟩ : ∃ q : Polynomial ℂ, q = rootPoly A (Q.colour j) *
    (Polynomial.X - Polynomial.C (-((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2))) := ⟨_, rfl⟩
  obtain ⟨r, hr, T, hT⟩ := exists_levels q.natDegree
  -- rings over the circle
  have hsep : ∀ {z w : ℂ}, z ∈ ball 0 1 → w ∈ sphere 0 1 → d w ≠ d z := fun hz hw h => by
    rw [hdi h] at hw
    exact (mem_ball_zero_iff.1 hz).ne (mem_sphere_zero_iff_norm.1 hw)
  have hring : ∀ M : Set S.surface.carrier, Disjoint (d '' sphere 0 1) (closure M) →
      ∃ L : ℕ → FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured M × ℝ), ∀ k ≤ q.natDegree,
        shadow (L k) = (d '' sphere 0 1) ×ˢ ⋃ t ∈ T k, Icc (t - r) (t + r) := fun M hM => by
    have h : ∀ k, ∃ L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured M × ℝ), k ≤ q.natDegree →
        shadow L = (d '' sphere 0 1) ×ˢ ⋃ t ∈ T k, Icc (t - r) (t + r) := fun k => by
      by_cases hk : k ≤ q.natDegree
      · obtain ⟨L', hL'⟩ := exists_shadow_eq_rings (ι := Unit) (E := fun _ => d) (fun _ => hd)
          (fun _ => hdi) (fun a b h => (h rfl).elim) (M := M) (fun _ => hM) hr (T := fun _ => T k)
          fun _ => (hT k hk).2.1
        exact ⟨L', fun _ => hL'.trans (iUnion_const _)⟩
      · exact ⟨∅, fun h => (hk h).elim⟩
    choose L hL using h
    exact ⟨L, hL⟩
  have hsP : Disjoint (d '' sphere 0 1) (closure (intervalSet P)) := by
    rw [(isClosed_intervalSet P).closure_eq, disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ h
    obtain ⟨k, t, ht, h⟩ := (mem_intervalSet P).1 h
    by_cases hk : k = i
    · subst hk
      obtain ⟨z, hz, hz'⟩ := hdP t ht
      exact hsep hz hw (h.symm.trans hz'.symm)
    · exact hdP' k hk t ht (h ▸ mem_image_of_mem d (sphere_subset_closedBall hw))
  have hsQ : Disjoint (d '' sphere 0 1) (closure (intervalSet Q)) := by
    rw [(isClosed_intervalSet Q).closure_eq, disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ h
    obtain ⟨k, t, ht, h⟩ := (mem_intervalSet Q).1 h
    obtain rfl := hall k
    obtain ⟨z, hz, hz'⟩ := hdQ t ht
    exact hsep hz hw (h.symm.trans hz'.symm)
  have hVc : IsClosed ((fun w => (cylinderDiffeomorph S.surface w).2) '' V) :=
    (hV.isRelLink.isCompact_of_isRelLink.image (continuous_snd.comp
      (cylinderDiffeomorph S.surface).continuous)).isClosed
  have hsV : Disjoint (d '' sphere 0 1)
      (closure ((fun w => (cylinderDiffeomorph S.surface w).2) '' V)) := by
    rw [hVc.closure_eq, disjoint_left]
    rintro x hx ⟨w, hw, rfl⟩
    exact hVd w hw hx
  obtain ⟨LP, hLP⟩ := hring _ hsP
  obtain ⟨LQ, hLQ⟩ := hring _ hsQ
  obtain ⟨LV, hLV⟩ := hring _ hsV
  have hWP := fun k => isThrough_link_union (isThrough_strands P)
    (fun w hw => cableSet_subset_intervalSet P hw) (LP k)
  have hWQ := fun k => isThrough_link_union (isThrough_strands Q)
    (fun w hw => cableSet_subset_intervalSet Q hw) (LQ k)
  have hslide : ∀ k ≤ q.natDegree, throughMap hp hA' hV ∘ₗ throughMap hp hA' (hWQ k) =
      throughMap hp hA' (hWP k) ∘ₗ throughMap hp hA' hV := fun k hk =>
    throughMap_comp_link hp hA' hV (fun w hw => mem_image_of_mem _ hw) (LV k) _ _
      (congrArg (squeeze S.surface '' · ∪ Q.strands) ((hLQ k hk).trans (hLV k hk).symm))
      (congrArg (squeeze S.surface '' · ∪ P.strands) ((hLP k hk).trans (hLV k hk).symm))
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have htop : ∀ k ≤ q.natDegree, toState p A P ∘ₗ throughMap hp hA' (hWP k) =
      peripheralValue (A : ℂ) (P.colour i) ^ k • toState p A P := fun k hk => by
    have h := toState_comp_rings hp hA hA' (i := i) (by rintro rfl; exact absurd hodd (by decide))
      hd.contMDiff.continuous.continuousOn hdi.injOn (hdP 0 h0) (Subset.antisymm ?_
        (singleton_subset_iff.2 ⟨image_mono ball_subset_closedBall (hdP 0 h0), i, rfl⟩)) hr
      (hT k hk).2.1 (hLP k hk) (hWP k) rfl
    · rwa [(hT k hk).1] at h
    · rintro _ ⟨hx, k, rfl⟩
      by_cases hk : k = i
      · rw [hk]; rfl
      · exact (hdP' k hk 0 h0 hx).elim
  have hcol : ∀ k ≤ Q.colour j, Even k → k ∈ QuantumRep.evenColours p := fun k hk he =>
    QuantumRep.mem_evenColours.2 ⟨he, by omega⟩
  have hbot := sum_rings_strands_eq_zero hp hA hA' hQ (j := j) (by
    rw [theoryColours, if_neg (Nat.not_even_iff_odd.2 hodd)]
    exact hcol _ le_rfl hj) (q := q) (hqd ▸ dvd_mul_right _ _) (by simp [hqd]) hr hT
    hd.contMDiff.continuous.continuousOn hdi.injOn (hdQ 0 h0) hLQ hWQ fun _ => rfl
  have hne : q.eval (peripheralValue (A : ℂ) (P.colour i)) ≠ 0 := by
    have hinj : ∀ k ≤ Q.colour j, Even k →
        peripheralValue (A : ℂ) (P.colour i) ≠ peripheralValue (A : ℂ) k := fun k hk he h =>
      absurd (QuantumRep.peripheralValue_injOn_evenColours hodd hA'
        (QuantumRep.mem_evenColours.2 ⟨hi, hip⟩) (hcol k hk he) h) (by omega)
    rw [hqd, Polynomial.eval_mul]
    refine mul_ne_zero (eval_rootPoly_ne_zero_of_ne fun k hk he => ?_) ?_
    · have h : Canon.Skein.Encircling.loopEigen A k = peripheralValue (A : ℂ) k := by
        rw [Canon.Skein.Encircling.loopEigen, peripheralValue, Units.val_inv_eq_inv_val]
        ring
      exact h ▸ hinj k hk (he.2 hj)
    · have h := hinj 0 (Nat.zero_le _) Even.zero
      rw [QuantumRep.peripheralValue_zero] at h
      simpa [sub_eq_zero] using h
  have key : q.eval (peripheralValue (A : ℂ) (P.colour i)) •
      (toState p A P ∘ₗ throughMap hp hA' hV) = 0 := by
    ext x
    have hb := congrArg (fun f => toState p A P (throughMap hp hA' hV (f x))) hbot
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, LinearMap.zero_apply,
      map_zero] at hb
    rw [LinearMap.smul_apply, Polynomial.eval_eq_sum_range, Finset.sum_smul, LinearMap.zero_apply,
      ← hb]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    exact (mul_smul _ _ _).trans (congrArg _ ((LinearMap.congr_fun (htop k hk')
      (throughMap hp hA' hV x)).symm.trans (congrArg (toState p A P)
        (LinearMap.congr_fun (hslide k hk') x).symm)))
  exact (smul_eq_zero.1 key).resolve_left hne

end FurtherTheorems.GraphLikeBasis
