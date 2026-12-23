/-
Two tuples joined by a domain have one class.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.BandShrink
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.FieldIndependence
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.SurfaceJumps
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.TurnLog

/-!
# Tuples joined by a domain

Let an integer function on the Heegaard surface, constant near every point off the curves, jump
across each curve by the passages between the points of two tuples on it, as the domain of a
class of Whitney disks does.  Then the fields of the two tuples have one class.  Over either
handlebody the transition between lifts of the two fields is an exponential times the turning
function of the tuples, and the integer function makes the two turning functions agree.

## Main results

* `FloerAnalysis.SpinClass.LowerFlow.Bands.exists_angles_jumps`
* `FloerAnalysis.SpinClass.mk_eq_mk_of_jumps`
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function PoleDegree EulerVect HeegaardFloer HeegaardFloer.IsGeneratorSpinClass

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

open _root_.FloerAnalysis _root_.FloerAnalysis.SpinClass
open FurtherProofs.RationalSurgery

namespace LowerFlow.Bands

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q}
  {F : LowerFlow w g} {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ} (B : Bands F L)

/-- The circle runs through the band at height zero. -/
theorem circle_subset_band (hC : ∀ i, IsCompact (F.circle i)) (hne : ∀ i, (F.circle i).Nonempty)
    (i : Fin g) : F.circle i ⊆ B.band i := fun q hq => by
  obtain ⟨θ, rfl⟩ := (B.mem_circle_iff_param hC hne).1 hq
  exact mem_image_of_mem _ ⟨⟨by linarith [B.ε_pos i], (B.ε_pos i).le⟩, mem_univ _⟩

/-- **The angles of two tuples and the jumps between them.** -/
theorem exists_angles_jumps {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {ι : S → M} (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hemb : Topology.IsEmbedding ι)
    (hdι : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x)) (hrange : range ι = F.level)
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (hLi : ∀ q, Injective (L q))
    {τ : ℤ} (hτ : τ = 1 ∨ τ = -1)
    (hsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L w (chartAt ℂ p₀) u)
    {a : Fin g → Circle → S} (ha : CurveFamily.IsCurveFamily a)
    (hcirc : ∀ i, range (fun s => ι (a i s)) = F.circle i) {X : Set S} (hX : IsClosed X)
    {f : S → ℤ} (hf : ∀ p ∉ (⋃ i, range (a i)) ∪ X, ∀ᶠ y in 𝓝 p, f y = f p) (s t : Fin g → ℝ)
    (hj : ∀ i θ, a i (Circle.exp θ) ∉ X → HasJump f (a i) θ (crossCount θ (s i) (t i))) :
    ∃ θs θt : Fin g → ℝ, (∀ i, B.param i (0, θs i) = ι (a i (Circle.exp (s i)))) ∧
      (∀ i, B.param i (0, θt i) = ι (a i (Circle.exp (t i)))) ∧
      ∀ i θ, ¬IsAngle (θs i) θ → ¬IsAngle (θt i) θ → (∀ p ∈ X, ι p ≠ B.param i (0, θ)) →
        ∀ᶠ δ in 𝓝[>] (0 : ℝ), τ * (f (invFun ι (B.param i (δ, θ))) -
          f (invFun ι (B.param i (-δ, θ)))) = B.o i * crossCount θ (θs i) (θt i) := by
  choose Φ ρ hρ hsurj hper hmono hΦ hjump using fun i => B.exists_surface_angle hι hemb hdι hrange
    hLc hLi i hτ hsign (ha.injective i) (ha.contMDiff i) (ha.velocity_ne_zero i) (hcirc i)
  choose θs hθs using fun i => hsurj i (s i)
  choose θt hθt using fun i => hsurj i (t i)
  refine ⟨θs, θt, fun i => by rw [← hΦ, hθs], fun i => by rw [← hΦ, hθt], fun i θ hs ht hX' => ?_⟩
  have hpX : a i (Circle.exp (Φ i θ)) ∉ X := fun h => hX' _ h (hΦ i θ)
  have : T2Space S := hemb.t2Space
  have hcl : IsClosed (X ∪ ⋃ j ∈ ({i}ᶜ : Set (Fin g)), range (a j)) :=
    hX.union ((Set.toFinite _).isClosed_biUnion fun j _ =>
      (isCompact_range (ha.continuous j)).isClosed)
  have hev : ∀ᶠ y in 𝓝 (a i (Circle.exp (Φ i θ))), y ∉ range (a i) →
      ∀ᶠ z in 𝓝 y, f z = f y := by
    filter_upwards [hcl.isOpen_compl.mem_nhds (show a i (Circle.exp (Φ i θ)) ∈ _ from fun h => by
      rcases h with h | h
      · exact hpX h
      · obtain ⟨j, hj', hj⟩ := mem_iUnion₂.1 h
        exact disjoint_left.1 (ha.disjoint hj') hj (mem_range_self _))] with y hy hyi
    refine hf y fun h => hy ?_
    rcases h with h | h
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact Or.inr (mem_iUnion₂.2 ⟨j, fun e => hyi (e ▸ hj), hj⟩)
    · exact Or.inl h
  filter_upwards [hjump i θ f _ hev (hj i _ hpX)] with δ hδ
  rw [hδ, ← hθs, ← hθt, crossCount_comp (hρ i) (hper i) (hmono i) hs ht]
  rcases hτ with rfl | rfl <;> rcases hρ i with h | h <;> simp [h]

variable [CompactSpace M]

/-- The set of lifts of a tuple is compact. -/
theorem isCompact_liftSet (hC : ∀ i, IsCompact (F.circle i)) (hne : ∀ i, (F.circle i).Nonempty)
    {O : Set M} (hO : ∃ U, IsOpen U ∧ O = U ∩ F.level) {η : ℝ} (hη0 : 0 < η) (hη : η < π)
    (θ : Fin g → ℝ) :
    IsCompact ((⋃ i, B.caps i) ∪ F.level \ (O ∪ ⋃ i, B.openRect i (θ i) η)) := by
  choose U hU hUe using fun i => (B.band_spec i (θ := θ i) hη0 hη).2.2.1
  obtain ⟨W, hW, rfl⟩ := hO
  refine (isCompact_iUnion fun i => (B.caps_spec i (hC i) (hne i)).1).union ?_
  rw [show F.level \ ((W ∩ F.level) ∪ ⋃ i, B.openRect i (θ i) η) = F.level \ (W ∪ ⋃ i, U i) by
    ext q
    constructor <;> rintro ⟨hq, h⟩ <;> refine ⟨hq, ?_⟩ <;> simpa [hUe, hq] using h]
  exact (F.isClosed_level.sdiff (hW.union (isOpen_iUnion hU))).isCompact

/-- The set of lifts of a tuple misses the trajectories of its points and of the base point. -/
theorem disjoint_trajectory_liftSet (hC : ∀ i, IsCompact (F.circle i))
    (hne : ∀ i, (F.circle i).Nonempty) {O : Set M} {z : M} (hzO : z ∈ O) (hz : z ∈ F.level)
    (hzb : ∀ i, z ∉ B.band i) {η : ℝ} (hη0 : 0 < η) {θ : Fin g → ℝ} {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ w) (h0 : γ 0 = z ∨ ∃ i, γ 0 = B.param i (0, θ i)) :
    Disjoint ((⋃ i, B.caps i) ∪ F.level \ (O ∪ ⋃ i, B.openRect i (θ i) η))
      (closure (range γ)) := by
  have hc : ∀ i, B.param i (0, θ i) ∈ F.circle i := fun i =>
    (B.mem_circle_iff_param hC hne).2 ⟨_, rfl⟩
  refine F.disjoint_trajectory hγ (h0.elim (fun h => h ▸ hz) fun ⟨i, h⟩ => h ▸ (hc i).1)
    fun q hq => ?_
  rcases hq with hq | hq
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hq
    obtain ⟨-, hw0, hexit⟩ := (B.caps_spec j (hC j) (hne j)).2 q hj
    refine ⟨hw0, fun hcr e => ?_⟩
    obtain ⟨hb, hnc⟩ := hexit hcr
    rw [e] at hb hnc
    rcases h0 with h | ⟨i, h⟩ <;> rw [h] at hb hnc
    · exact hzb j hb
    · by_cases hij : i = j
      · exact hnc (hij ▸ hc i)
      · exact disjoint_left.1 (B.disjoint hij) (B.circle_subset_band hC hne i (hc i)) hb
  · refine ⟨F.ne_zero_of_level hq.1, fun _ e => hq.2 ?_⟩
    rw [F.exit_level hq.1] at e
    rcases h0 with h | ⟨i, h⟩ <;> rw [e, h]
    · exact Or.inl hzO
    · exact Or.inr (mem_iUnion.2 ⟨i, (0, θ i),
        ⟨⟨by linarith [B.ε_pos i], B.ε_pos i⟩, by linarith, by linarith⟩, rfl⟩)

end LowerFlow.Bands

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {g : ℕ} {H₁ H₂ : Set M}
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [PreconnectedSpace S] {ι : S → M} {a b : Fin g → Circle → S} {z : S} {x y : Fin g → S}
  {w v v' : ∀ q : M, TangentSpace (𝓡 3) q}

/-- **Joined tuples have one class.** -/
theorem mk_eq_mk_of_jumps
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hH : H₁ ∪ H₂ = univ)
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hemb : Topology.IsEmbedding ι)
    (hdι : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x)) (hrange : range ι = H₁ ∩ H₂)
    (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
    (hfin : ∀ i j, (range (a i) ∩ range (b j)).Finite)
    (hw : IsCompatibleField H₁ H₂ (fun i => ι ∘ a i) (fun j => ι ∘ b j) w)
    (hza : ∀ i, z ∉ range (a i)) (hzb : ∀ j, z ∉ range (b j)) {f : S → ℤ}
    (hf : ∀ p ∉ (⋃ i, range (a i)) ∪ ⋃ j, range (b j), ∀ᶠ q in 𝓝 p, f q = f p)
    (πx πy : Equiv.Perm (Fin g)) {s t s' t' : Fin g → ℝ}
    (hs : ∀ k, a k (Circle.exp (s k)) = x k) (ht : ∀ k, a k (Circle.exp (t k)) = y k)
    (hs' : ∀ k, b k (Circle.exp (s' k)) = y (πy k)) (ht' : ∀ k, b k (Circle.exp (t' k)) = x (πx k))
    (hja : ∀ k θ, (∀ j, a k (Circle.exp θ) ∉ range (b j)) →
      HasJump f (a k) θ (crossCount θ (s k) (t k)))
    (hjb : ∀ k θ, (∀ j, b k (Circle.exp θ) ∉ range (a j)) →
      HasJump f (b k) θ (crossCount θ (s' k) (t' k)))
    (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v)
    (hv' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v')
    (h : SpinBalls.IsBallChange w (ι z) (ι ∘ x) v)
    (h' : SpinBalls.IsBallChange w (ι z) (ι ∘ y) v') :
    Manifold.VectorFieldClass.mk v hv = Manifold.VectorFieldClass.mk v' hv' := by
  classical
  obtain ⟨F, hFb, hFl, hFc⟩ := exists_lowerFlow hw hH
  obtain ⟨G, hGb, hGl, hGc⟩ := exists_lowerFlow (isCompatibleField_neg hw)
    ((union_comm _ _).trans hH)
  have hlev : G.level = F.level := by rw [hGl, hFl, inter_comm]
  set L := frameMap he
  set L₂ : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ := fun q => -L q
  have hLi : ∀ q, Injective (L q) := injective_frameMap he
  have hLc := continuous_frameMap he
  have hLi₂ : ∀ q, Injective (L₂ q) := fun q => neg_injective.comp (hLi q)
  have hL₂ : ∀ q (a : TangentSpace (𝓡 3) q), L₂ q (-a) = L q a := fun q a => by simp [L₂]
  have hrange' : range ι = F.level := hrange.trans hFl.symm
  obtain ⟨τ, hτ, hsign⟩ := exists_surfaceSign hι hdι hLc hLi F.f_smooth
    (fun p => show ι p ∈ F.level from hrange'.le (mem_range_self p))
    (V := w) (continuous_frame hLc hw.1.continuous)
    fun p => (F.increasing _ (F.ne_zero_of_level (hrange'.le (mem_range_self p)))).ne'
  have hsign₂ : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L₂ (fun q => -w q) (chartAt ℂ p₀) u := fun p₀ u hu => by
    refine (hsign p₀ u hu).trans_eq ?_
    have hneg : ∀ c : ℂ, chartVel ι L₂ (chartAt ℂ p₀) u c = -chartVel ι L (chartAt ℂ p₀) u c :=
      fun c => rfl
    have htn : ∀ N A B : ℝ × ℂ, triple N (-A) (-B) = triple N A B := fun N A B => by
      simp [triple]
      ring
    simp only [surfaceTriple, hneg, hL₂]
    exact congrArg _ (htn _ _ _).symm
  have hFc' : ∀ i, range (fun c => ι (a i c)) = F.circle i := fun i => (hFc i).symm
  have hGc' : ∀ j, range (fun c => ι (b j c)) = G.circle j := fun j => (hGc j).symm
  have hC : ∀ i, IsCompact (F.circle i) := fun i =>
    hFc' i ▸ isCompact_range (hemb.continuous.comp (ha.continuous i))
  have hne : ∀ i, (F.circle i).Nonempty := fun i => hFc' i ▸ range_nonempty _
  have hC' : ∀ j, IsCompact (G.circle j) := fun j =>
    hGc' j ▸ isCompact_range (hemb.continuous.comp (hb.continuous j))
  have hne' : ∀ j, (G.circle j).Nonempty := fun j => hGc' j ▸ range_nonempty _
  have hmemF : ∀ {p : S} {i}, ι p ∈ F.circle i ↔ p ∈ range (a i) := fun {p i} => by
    rw [← hFc' i]
    exact ⟨fun ⟨c, hc⟩ => ⟨c, hemb.injective hc⟩, fun ⟨c, hc⟩ => ⟨c, congrArg ι hc⟩⟩
  have hmemG : ∀ {p : S} {j}, ι p ∈ G.circle j ↔ p ∈ range (b j) := fun {p j} => by
    rw [← hGc' j]
    exact ⟨fun ⟨c, hc⟩ => ⟨c, hemb.injective hc⟩, fun ⟨c, hc⟩ => ⟨c, congrArg ι hc⟩⟩
  have hcd : Pairwise fun i j => Disjoint (F.circle i) (F.circle j) := fun i j hij =>
    disjoint_left.2 fun q hqi hqj => hij (F.injective (tendsto_nhds_unique hqi.2 hqj.2))
  have hcd' : Pairwise fun i j => Disjoint (G.circle i) (G.circle j) := fun i j hij =>
    disjoint_left.2 fun q hqi hqj => hij (G.injective (tendsto_nhds_unique hqi.2 hqj.2))
  have hzF : ι z ∈ F.level := hrange'.le (mem_range_self z)
  have hzc : ∀ i, ι z ∉ F.circle i := fun i h => hza i (hmemF.1 h)
  have hzc' : ∀ j, ι z ∉ G.circle j := fun j h => hzb j (hmemG.1 h)
  -- the upper disc and bands
  obtain ⟨O₂, D₂, hzO₂, hOD₂, hD₂, hD₂c, hO₂, hD₂p, hD₂n, hD₂log, hext₂⟩ :=
    G.exists_sourceDisc (hlev.ge hzF) ((G.tendsto_atBot_of_level (hlev.ge hzF)).resolve_right
      fun ⟨j, hj⟩ => hzc' j hj) (V := ((⋃ i, F.circle i) ∪ ⋃ j, G.circle j)ᶜ)
      ((isCompact_iUnion hC).union (isCompact_iUnion hC')).isClosed.isOpen_compl
        (by simp [hzc, hzc'])
  obtain ⟨V', hV', hCV', hVD', hVd'⟩ := exists_pairwise_separated hC' hD₂c hcd' fun j =>
    disjoint_left.2 fun q hq hqD => (hD₂ hqD).2 (Or.inr (mem_iUnion.2 ⟨j, hq⟩))
  obtain ⟨B', hB'V⟩ := G.exists_bands (L := L₂) hLc.neg hLi₂ hC' hne' hV' hCV' hVd'
  obtain ⟨θy', θx', hθy', hθx', hjump'⟩ := B'.exists_angles_jumps hι hemb hdι
    (hrange'.trans hlev.symm) hLc.neg hLi₂ hτ hsign₂ hb hGc' (X := ⋃ i, range (a i))
    (isCompact_iUnion fun i => isCompact_range (ha.continuous i)).isClosed
    (fun p hp => hf p (by rwa [union_comm])) s' t'
    fun k θ hk => hjb k θ fun j hj => hk (mem_iUnion.2 ⟨j, hj⟩)
  -- the narrow upper rectangles
  obtain ⟨η', ⟨hη'0, hη'⟩, hη'd⟩ :=
    ((eventually_of_mem (Ioo_mem_nhdsGT Real.pi_pos) fun _ h => h).and
    (eventually_all.2 fun j : Fin g => show ∀ᶠ η in 𝓝[>] (0 : ℝ), ¬IsAngle (θx' j) (θy' j) →
        Disjoint (G.rect j (B'.R j) (B'.ε j) (θx' j) η) (G.rect j (B'.R j) (B'.ε j) (θy' j) η) by
      by_cases hj : IsAngle (θx' j) (θy' j)
      · exact Eventually.of_forall fun η h => absurd hj h
      · exact (B'.eventually_disjoint_rect j hj).mono fun η h _ => h)).exists
  set ang : Fin g × Bool → ℝ := fun k => bif k.2 then θy' k.1 else θx' k.1
  choose hbc' hbl' hbO' hb0' hpO' hrO' hrect' hedge' hAc' hlog' using fun k : Fin g × Bool =>
    G.exists_band_disc k.1 (B'.isRadius k.1) (B'.ε_pos k.1) (B'.ε_le k.1) (B'.crossing k.1)
      (B'.inj k.1) (θ₀ := ang k) hη'0 hη'
  choose hrc' hrb' hrp' hrn' hrlog' using hrect'
  choose U' hU' hUe' using hrO'
  obtain ⟨U₂, hU₂, hUe₂⟩ := id hO₂
  -- the lower disc and bands inside them
  obtain ⟨O₁, D₁, hzO₁, hOD₁, hD₁, hD₁c, hO₁, -, -, -, hext₁⟩ :=
    F.exists_sourceDisc hzF ((F.tendsto_atBot_of_level hzF).resolve_right
      fun ⟨i, hi⟩ => hzc i hi) (V := U₂ ∩ (⋃ i, F.circle i)ᶜ)
      (hU₂.inter (isCompact_iUnion hC).isClosed.isOpen_compl)
      ⟨(hUe₂.le hzO₂).1, by simp [hzc]⟩
  obtain ⟨V, hV, hCV, hVD, hVd⟩ := exists_pairwise_separated hC hD₁c hcd fun i =>
    disjoint_left.2 fun q hq hqD => (hD₁ hqD).2.2 (mem_iUnion.2 ⟨i, hq⟩)
  obtain ⟨B₀, hB₀V⟩ := F.exists_bands (L := L) hLc hLi hC hne hV hCV hVd
  obtain ⟨θx, θy, hθx, hθy, hjump⟩ := B₀.exists_angles_jumps hι hemb hdι hrange' hLc hLi hτ hsign
    ha hFc' (X := ⋃ j, range (b j))
    (isCompact_iUnion fun j => isCompact_range (hb.continuous j)).isClosed hf s t
    fun k θ hk => hja k θ fun j hj => hk (mem_iUnion.2 ⟨j, hj⟩)
  set W := ⋃ k : Fin g × Bool, U' k
  have hxW : ∀ i, B₀.param i (0, θx i) ∈ W := fun i => by
    refine mem_iUnion.2 ⟨(πx.symm i, false), ((hUe' _).le ?_).1⟩
    rw [hθx, hs]
    convert hpO' (πx.symm i, false) using 1
    show ι (x i) = B'.param (πx.symm i) (0, θx' (πx.symm i))
    rw [hθx', ht', Equiv.apply_symm_apply]
  have hyW : ∀ i, B₀.param i (0, θy i) ∈ W := fun i => by
    refine mem_iUnion.2 ⟨(πy.symm i, true), ((hUe' _).le ?_).1⟩
    rw [hθy, ht]
    convert hpO' (πy.symm i, true) using 1
    show ι (y i) = B'.param (πy.symm i) (0, θy' (πy.symm i))
    rw [hθy', hs', Equiv.apply_symm_apply]
  obtain ⟨η, ⟨hη0, hη⟩, hηW⟩ := ((eventually_of_mem (Ioo_mem_nhdsGT Real.pi_pos) fun _ h => h).and
    (eventually_all.2 fun i : Fin g =>
      (B₀.eventually_rect_subset i (isOpen_iUnion hU') (hxW i)).and
        (B₀.eventually_rect_subset i (isOpen_iUnion hU') (hyW i)))).exists
  obtain ⟨B, hBR, hBo, hBb, hBε⟩ := B₀.exists_shrink hη0
  have hBp : ∀ i, B.param i = B₀.param i := fun i => by simp [LowerFlow.Bands.param, hBR]
  have hrectW : ∀ i θ, θ = θx i ∨ θ = θy i →
      B.openRect i θ η ⊆ ⋃ k : Fin g × Bool, B'.openRect k.1 (ang k) η' := by
    rintro i θ hθ _ ⟨⟨δ, r⟩, ⟨hδ, hr⟩, rfl⟩
    have hδ' : |δ| ≤ η := (abs_lt.2 hδ).le.trans (hBε i)
    have hr' : |r - θ| ≤ η := abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hW' : B.param i (δ, r) ∈ W := by
      rw [hBp]
      rcases hθ with rfl | rfl
      exacts [(hηW i).1 δ r hδ' hr', (hηW i).2 δ r hδ' hr']
    obtain ⟨k, hk⟩ := mem_iUnion.1 hW'
    refine mem_iUnion.2 ⟨k, (hUe' k).ge ⟨hk, hlev.ge ?_⟩⟩
    exact F.exit_mem_level (B.crossing i δ r (abs_lt.2 hδ).le)
  have hBV : ∀ i, B.band i ⊆ V i := fun i => (hBb i).trans (hB₀V i)
  have hOb : ∀ i, Disjoint O₁ (B.band i) := fun i => ((hVD i).mono (hBV i) hOD₁).symm
  have hOb' : ∀ j, Disjoint O₂ (B'.band j) := fun j => ((hVD' j).mono (hB'V j) hOD₂).symm
  have hzb₁ : ∀ i, ι z ∉ B.band i := fun i => disjoint_left.1 (hOb i) hzO₁
  have hzb₂ : ∀ j, ι z ∉ B'.band j := fun j => disjoint_left.1 (hOb' j) hzO₂
  -- the fields changed off the sets of lifts
  set Kx := ((⋃ i, B.caps i) ∪ F.level \ (O₁ ∪ ⋃ i, B.openRect i (θx i) η)) ∪
    ((⋃ j, B'.caps j) ∪ G.level \ (O₂ ∪ ⋃ j, B'.openRect j (θx' j) η'))
  set Ky := ((⋃ i, B.caps i) ∪ F.level \ (O₁ ∪ ⋃ i, B.openRect i (θy i) η)) ∪
    ((⋃ j, B'.caps j) ∪ G.level \ (O₂ ∪ ⋃ j, B'.openRect j (θy' j) η'))
  have hoff : ∀ (θ₁ θ₂ : Fin g → ℝ) (p : Fin g → M), (∀ k, ∃ i, p k = B.param i (0, θ₁ i)) →
      (∀ k, ∃ j, p k = B'.param j (0, θ₂ j)) → ∀ γ : ℝ → M, IsMIntegralCurve γ w →
        (γ 0 = ι z ∨ ∃ k, γ 0 = p k) →
        Disjoint (((⋃ i, B.caps i) ∪ F.level \ (O₁ ∪ ⋃ i, B.openRect i (θ₁ i) η)) ∪
          ((⋃ j, B'.caps j) ∪ G.level \ (O₂ ∪ ⋃ j, B'.openRect j (θ₂ j) η')))
          (closure (range γ)) := by
    intro θ₁ θ₂ p h₁ h₂ γ hγ h0
    refine (B.disjoint_trajectory_liftSet hC hne hzO₁ hzF hzb₁ hη0 hγ
      (h0.imp id fun ⟨k, hk⟩ => (h₁ k).imp fun i hi => hk.trans hi)).union_left ?_
    rw [← (neg_surjective (G := ℝ)).range_comp γ]
    exact B'.disjoint_trajectory_liftSet hC' hne' hzO₂ (hlev.ge hzF) hzb₂ hη'0
      (isMIntegralCurve_comp_neg hγ) (by
        simpa using h0.imp id fun ⟨k, hk⟩ => (h₂ k).imp fun j hj => hk.trans hj)
  have hKc : ∀ θ₁ θ₂ : Fin g → ℝ, IsCompact (((⋃ i, B.caps i) ∪
      F.level \ (O₁ ∪ ⋃ i, B.openRect i (θ₁ i) η)) ∪
      ((⋃ j, B'.caps j) ∪ G.level \ (O₂ ∪ ⋃ j, B'.openRect j (θ₂ j) η'))) := fun θ₁ θ₂ =>
    (B.isCompact_liftSet hC hne hO₁ hη0 hη θ₁).union (B'.isCompact_liftSet hC' hne' hO₂ hη'0 hη' θ₂)
  obtain ⟨u, hu, hueq, huK⟩ := SpinBalls.exists_eqOn_compact hw 1 πx.symm
    (x := ι ∘ x) (fun k => ⟨Circle.exp (s k), congrArg ι (hs k)⟩)
    (fun k => ⟨Circle.exp (t' (πx.symm k)), by simp [ht']⟩) (hFl ▸ hzF) hv h (P := Kx) (hKc _ _)
    (hoff θx θx' (ι ∘ x) (fun k => ⟨k, by rw [hBp, hθx, hs]; rfl⟩)
      fun k => ⟨πx.symm k, by simp [hθx', ht']⟩)
  obtain ⟨u', hu', hueq', huK'⟩ := SpinBalls.exists_eqOn_compact hw 1 πy.symm
    (x := ι ∘ y) (fun k => ⟨Circle.exp (t k), congrArg ι (ht k)⟩)
    (fun k => ⟨Circle.exp (s' (πy.symm k)), by simp [hs']⟩) (hFl ▸ hzF) hv' h' (P := Ky) (hKc _ _)
    (hoff θy θy' (ι ∘ y) (fun k => ⟨k, by rw [hBp, hθy, ht]; rfl⟩)
      fun k => ⟨πy.symm k, by simp [hθy', hs']⟩)
  rw [← hueq, ← hueq']
  -- lifts over the two sides
  set n : M → ℝ × ℂ := fun q => frameCoord he q (u q)
  set n' : M → ℝ × ℂ := fun q => frameCoord he q (u' q)
  have hn0 : ∀ q, n q ≠ 0 := fun q => frameCoord_ne_zero he (hu.2.1 q)
  have hn0' : ∀ q, n' q ≠ 0 := fun q => frameCoord_ne_zero he (hu'.2.1 q)
  obtain ⟨s₁, hs₁, hs₁p⟩ := F.exists_lift_below (continuous_frameCoord he hu.1) hn0
  obtain ⟨s₂, hs₂, hs₂p⟩ := G.exists_lift_below (continuous_frameCoord he hu.1) hn0
  obtain ⟨t₁, ht₁, ht₁p⟩ := F.exists_lift_below (continuous_frameCoord he hu'.1) hn0'
  obtain ⟨t₂, ht₂, ht₂p⟩ := G.exists_lift_below (continuous_frameCoord he hu'.1) hn0'
  have hFlb : F.level ⊆ F.below := fun q hq => F.mem_below_of_level hq
  have hGlb : F.level ⊆ G.below := fun q hq => G.mem_below_of_level (hlev.ge hq)
  have hn : ∀ q ∈ Kx, n q = L q (w q) := fun q hq => by
    show frameCoord he q (u q) = _
    rw [huK q hq]
    exact (frameMap_apply he q _).symm
  have hn' : ∀ q ∈ Ky, n' q = L q (w q) := fun q hq => by
    show frameCoord he q (u' q) = _
    rw [huK' q hq]
    exact (frameMap_apply he q _).symm
  have hsub₁ : ∀ θ : Fin g → ℝ,
      (⋃ i, B.caps i) ∪ F.level \ (O₁ ∪ ⋃ i, B.openRect i (θ i) η) ⊆ F.below := fun θ =>
    union_subset (iUnion_subset fun i q hq => ((B.caps_spec i (hC i) (hne i)).2 q hq).1)
      fun q hq => hFlb hq.1
  have hsub₂ : ∀ θ : Fin g → ℝ,
      (⋃ j, B'.caps j) ∪ G.level \ (O₂ ∪ ⋃ j, B'.openRect j (θ j) η') ⊆ G.below := fun θ =>
    union_subset (iUnion_subset fun j q hq => ((B'.caps_spec j (hC' j) (hne' j)).2 q hq).1)
      fun q hq => G.mem_below_of_level hq.1
  -- the two sides
  have hturns : ∀ (θ : Fin g → ℝ) {s : M → ℂ × ℂ}, ContinuousOn s F.below →
      (∀ q ∈ (⋃ i, B.caps i) ∪ F.level \ (O₁ ∪ ⋃ i, B.openRect i (θ i) η),
        IsSpinor (L q (w q)) (s q) ∧ s q ≠ 0) → ∀ i, B.HasEdgeTurns i s := fun θ s hs hsp i =>
    B.hasEdgeTurns_of_caps i hLc hLi
      (hs.mono (((subset_iUnion B.caps i).trans subset_union_left).trans (hsub₁ θ)))
      fun q hq => hsp q (Or.inl (mem_iUnion.2 ⟨i, hq⟩))
  have hturns' : ∀ (θ : Fin g → ℝ) {s : M → ℂ × ℂ}, ContinuousOn s G.below →
      (∀ q ∈ (⋃ j, B'.caps j) ∪ G.level \ (O₂ ∪ ⋃ j, B'.openRect j (θ j) η'),
        IsSpinor (L₂ q (-w q)) (s q) ∧ s q ≠ 0) → ∀ j, B'.HasEdgeTurns j s := fun θ s hs hsp j =>
    B'.hasEdgeTurns_of_caps j hLc.neg hLi₂
      (hs.mono (((subset_iUnion B'.caps j).trans subset_union_left).trans (hsub₂ θ)))
      fun q hq => hsp q (Or.inl (mem_iUnion.2 ⟨j, hq⟩))
  have hs₁' : ∀ q ∈ (⋃ i, B.caps i) ∪ F.level \ (O₁ ∪ ⋃ i, B.openRect i (θx i) η),
      IsSpinor (L q (w q)) (s₁ q) ∧ s₁ q ≠ 0 :=
    fun q hq => hn q (Or.inl hq) ▸ hs₁p q (hsub₁ θx hq)
  have ht₁' : ∀ q ∈ (⋃ i, B.caps i) ∪ F.level \ (O₁ ∪ ⋃ i, B.openRect i (θy i) η),
      IsSpinor (L q (w q)) (t₁ q) ∧ t₁ q ≠ 0 :=
    fun q hq => hn' q (Or.inl hq) ▸ ht₁p q (hsub₁ θy hq)
  have hs₂' : ∀ q ∈ (⋃ j, B'.caps j) ∪ G.level \ (O₂ ∪ ⋃ j, B'.openRect j (θx' j) η'),
      IsSpinor (L₂ q (-w q)) (s₂ q) ∧ s₂ q ≠ 0 := fun q hq => by
    rw [hL₂]; exact hn q (Or.inr hq) ▸ hs₂p q (hsub₂ θx' hq)
  have ht₂' : ∀ q ∈ (⋃ j, B'.caps j) ∪ G.level \ (O₂ ∪ ⋃ j, B'.openRect j (θy' j) η'),
      IsSpinor (L₂ q (-w q)) (t₂ q) ∧ t₂ q ≠ 0 := fun q hq => by
    rw [hL₂]; exact hn' q (Or.inr hq) ▸ ht₂p q (hsub₂ θy' hq)
  obtain ⟨A₁, h₁, hA₁, hA₁0, hh₁, he₁⟩ := B.exists_twist_extension hLc hLi hC hne hO₁ hOb hext₁
    hη0 hη θx θy (hs₁.mono (subset_union_right.trans (hsub₁ θx)))
    (ht₁.mono (subset_union_right.trans (hsub₁ θy))) (fun q hq => hs₁' q (Or.inr hq))
    (fun q hq => ht₁' q (Or.inr hq)) (hturns θx hs₁ hs₁') (hturns θy ht₁ ht₁')
  obtain ⟨A₂, h₂, hA₂, hA₂0, hh₂, he₂⟩ := B'.exists_twist_extension hLc.neg hLi₂ hC' hne' hO₂ hOb'
    hext₂ hη'0 hη' θx' θy' (hs₂.mono (subset_union_right.trans (hsub₂ θx')))
    (ht₂.mono (subset_union_right.trans (hsub₂ θy'))) (fun q hq => hs₂' q (Or.inr hq))
    (fun q hq => ht₂' q (Or.inr hq)) (hturns' θx' hs₂ hs₂') (hturns' θy' ht₂ ht₂')
  set P₂ := G.level \ (O₂ ∪ ⋃ j, (B'.openRect j (θx' j) η' ∪ B'.openRect j (θy' j) η')) with hP₂
  have hangU : ∀ k : Fin g × Bool, B'.openRect k.1 (ang k) η' ⊆
      ⋃ j, (B'.openRect j (θx' j) η' ∪ B'.openRect j (θy' j) η') := by
    rintro ⟨j, b⟩ q hq
    refine mem_iUnion.2 ⟨j, ?_⟩
    cases b
    exacts [Or.inl hq, Or.inr hq]
  have h21 : P₂ ⊆ F.level \ (O₁ ∪ ⋃ i, (B.openRect i (θx i) η ∪ B.openRect i (θy i) η)) :=
    fun q hq => ⟨hlev.le hq.1, fun hO => hq.2 (by
      rcases hO with hO | hO
      · exact Or.inl (hUe₂.ge ⟨(hD₁ (hOD₁ hO)).2.1, hq.1⟩)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hO
        obtain ⟨k, hk⟩ := mem_iUnion.1 (hi.elim (fun h => hrectW i _ (Or.inl rfl) h)
          fun h => hrectW i _ (Or.inr rfl) h)
        exact Or.inr (hangU k hk))⟩
  -- the turning functions agree
  obtain ⟨Λ₀, hΛ₀, hΛ₀e⟩ := B.exists_log_turns B' hlev hC hne hC' hne'
    (fun i j => by
      refine ((hfin i j).image ι).subset fun q hq => ?_
      obtain ⟨p, rfl⟩ := hrange'.ge hq.1.1
      exact ⟨p, ⟨hmemF.1 hq.1, hmemG.1 hq.2⟩, rfl⟩)
    θx θy θx' θy' (N := fun q => f (invFun ι q)) (c := τ)
    (fun q hq => by
      obtain ⟨p, rfl⟩ := hrange'.ge hq.1
      have hp : p ∉ (⋃ i, range (a i)) ∪ ⋃ j, range (b j) := fun h => hq.2 (h.imp
        (fun h => mem_iUnion.2 ((mem_iUnion.1 h).imp fun _ => hmemF.2))
        fun h => mem_iUnion.2 ((mem_iUnion.1 h).imp fun _ => hmemG.2))
      rw [← hrange', ← hemb.map_nhds_eq, eventually_map]
      filter_upwards [hf p hp] with r hr
      simpa [leftInverse_invFun hemb.injective _] using hr)
    (fun i θ hx hy hG => by
      rw [hBp, hBo]
      refine hjump i θ hx hy fun p hp e => ?_
      obtain ⟨j, hj⟩ := mem_iUnion.1 hp
      exact hG j (by rw [hBp, ← e]; exact hmemG.2 hj))
    (fun j θ hx hy hF => by
      filter_upwards [hjump' j θ hy hx (fun p hp e => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hp
        exact hF i (e ▸ hmemF.2 hi))] with δ hδ
      rw [hδ]
      simp only [crossCount]
      ring)
    (lt_min hη0 hη'0) ((min_le_left η η').trans_lt hη) (P := P₂) (fun q hq => hlev.le hq.1)
    (fun q hq i => by
      have hmono : ∀ θ₀, B.openRect i θ₀ (min η η') ⊆ B.openRect i θ₀ η := fun θ₀ =>
        image_mono (Set.prod_mono le_rfl (Ioo_subset_Ioo
          (by linarith [min_le_left η η']) (by linarith [min_le_left η η'])))
      exact ⟨fun h => (h21 hq).2 (Or.inr (mem_iUnion.2 ⟨i, Or.inl (hmono _ h)⟩)),
        fun h => (h21 hq).2 (Or.inr (mem_iUnion.2 ⟨i, Or.inr (hmono _ h)⟩))⟩)
    (fun q hq j => by
      have hmono : ∀ θ₀, B'.openRect j θ₀ (min η η') ⊆ B'.openRect j θ₀ η' := fun θ₀ =>
        image_mono (Set.prod_mono le_rfl (Ioo_subset_Ioo
          (by linarith [min_le_right η η']) (by linarith [min_le_right η η'])))
      exact ⟨fun h => hq.2 (Or.inr (mem_iUnion.2 ⟨j, Or.inl (hmono _ h)⟩)),
        fun h => hq.2 (Or.inr (mem_iUnion.2 ⟨j, Or.inr (hmono _ h)⟩))⟩)
  -- the discrepancy has a logarithm
  set φ : M → ℂ := fun q => spinorFactor (s₁ q) (s₂ q)
  set φ' : M → ℂ := fun q => spinorFactor (t₁ q) (t₂ q)
  have hφe : ∀ q ∈ F.level, s₂ q = (φ q * (s₁ q).1, φ q * (s₁ q).2) := fun q hq =>
    eq_spinorFactor (hn0 q) (hs₁p q (hFlb hq)).1 (hs₁p q (hFlb hq)).2 (hs₂p q (hGlb hq)).1
  have hφe' : ∀ q ∈ F.level, t₂ q = (φ' q * (t₁ q).1, φ' q * (t₁ q).2) := fun q hq =>
    eq_spinorFactor (hn0' q) (ht₁p q (hFlb hq)).1 (ht₁p q (hFlb hq)).2 (ht₂p q (hGlb hq)).1
  have hφ0 : ∀ q ∈ F.level, φ q ≠ 0 := fun q hq e =>
    (hs₂p q (hGlb hq)).2 (by rw [hφe q hq, e]; simp)
  have hφ0' : ∀ q ∈ F.level, φ' q ≠ 0 := fun q hq e =>
    (ht₂p q (hGlb hq)).2 (by rw [hφe' q hq, e]; simp)
  have hφc : ContinuousOn φ F.level :=
    continuousOn_spinorFactor (hs₁.mono hFlb) (hs₂.mono hGlb) fun q hq => (hs₁p q (hFlb hq)).2
  have hφc' : ContinuousOn φ' F.level :=
    continuousOn_spinorFactor (ht₁.mono hFlb) (ht₂.mono hGlb) fun q hq => (ht₁p q (hFlb hq)).2
  set ρ : M → ℂ := fun q => φ' q / φ q * (A₁ q / A₂ q)
  have hρc : ContinuousOn ρ F.level := (hφc'.div hφc hφ0).mul
    ((hA₁.mono hFlb).div (hA₂.mono hGlb) fun q hq => hA₂0 q (hGlb hq))
  have hρ0 : ∀ q ∈ F.level, ρ q ≠ 0 := fun q hq => mul_ne_zero
    (div_ne_zero (hφ0' q hq) (hφ0 q hq)) (div_ne_zero (hA₁0 q (hFlb hq)) (hA₂0 q (hGlb hq)))
  have hρP : ∀ q ∈ P₂, Complex.exp (h₂ q - h₁ q - Λ₀ q) = ρ q := fun q hq => by
    have hq₁ := h21 hq
    have hl := hq₁.1
    have hnq : n q = L q (w q) := hn q (Or.inr (Or.inr ⟨hq.1, fun h => hq.2 (h.imp id fun h =>
      iUnion_mono (fun j => subset_union_left) h)⟩))
    have hnq' : n' q = L q (w q) := hn' q (Or.inr (Or.inr ⟨hq.1, fun h => hq.2 (h.imp id fun h =>
      iUnion_mono (fun j => subset_union_right) h)⟩))
    have e₁ := eq_spinorFactor (hn0 q) (hs₁p q (hFlb hl)).1 (hs₁p q (hFlb hl)).2
      (show IsSpinor (n q) (t₁ q) by rw [hnq, ← hnq']; exact (ht₁p q (hFlb hl)).1)
    have e₂ := eq_spinorFactor (hn0 q) (hs₂p q (hGlb hl)).1 (hs₂p q (hGlb hl)).2
      (show IsSpinor (n q) (t₂ q) by rw [hnq, ← hnq']; exact (ht₂p q (hGlb hl)).1)
    rw [he₁ q hq₁] at e₁
    rw [he₂ q hq] at e₂
    have key : φ' q * (A₁ q * Complex.exp (h₁ q) *
          Complex.exp (2 * π * Complex.I * B.turn θx θy q)) =
        A₂ q * Complex.exp (h₂ q) * Complex.exp (2 * π * Complex.I * B'.turn θx' θy' q) * φ q := by
      have h3 := hφe' q hl
      rw [e₁, e₂, hφe q hl] at h3
      simp only [← mul_assoc] at h3
      have h4 := spinorFactor_mul (hs₁p q (hFlb hl)).2
      rw [← h4 (φ' q * (A₁ q * Complex.exp (h₁ q) *
          Complex.exp (2 * π * Complex.I * B.turn θx θy q))),
        ← h4 (A₂ q * Complex.exp (h₂ q) *
          Complex.exp (2 * π * Complex.I * B'.turn θx' θy' q) * φ q)]
      congr 1
      rw [h3]
      simp only [← mul_assoc]
    rw [Complex.exp_sub, Complex.exp_sub, hΛ₀e q hq]
    have := hφ0 q hl; have := hA₂0 q (hGlb hl); have := Complex.exp_ne_zero (h₁ q)
    have := Complex.exp_ne_zero (2 * π * Complex.I * B.turn θx θy q)
    have := Complex.exp_ne_zero (2 * π * Complex.I * B'.turn θx' θy' q)
    show _ = φ' q / φ q * (A₁ q / A₂ q)
    field_simp
    linear_combination -key
  -- glue over the upper discs
  set K := {k : Fin g × Bool // k.2 = false ∨ ¬IsAngle (θx' k.1) (θy' k.1)}
  set O : Option K → Set M := fun k => k.elim O₂ fun k => B'.openRect k.1.1 (ang k.1) η'
  set D : Option K → Set M :=
    fun k => k.elim D₂ fun k => G.rect k.1.1 (B'.R k.1.1) (B'.ε k.1.1) (ang k.1) η'
  have hOU : ⋃ k, O k = O₂ ∪ ⋃ j, (B'.openRect j (θx' j) η' ∪ B'.openRect j (θy' j) η') := by
    refine Subset.antisymm (iUnion_subset fun k => ?_) ?_
    · cases k with
      | none => exact subset_union_left
      | some k => exact (hangU k.1).trans subset_union_right
    · refine union_subset (subset_iUnion O none) (iUnion_subset fun j => union_subset ?_ ?_)
      · exact subset_iUnion O (some ⟨(j, false), Or.inl rfl⟩)
      · by_cases hj : IsAngle (θx' j) (θy' j)
        · rw [B'.openRect_eq_of_isAngle j hj]
          exact subset_iUnion O (some ⟨(j, false), Or.inl rfl⟩)
        · exact subset_iUnion O (some ⟨(j, true), Or.inr hj⟩)
  have hDV : ∀ k : K, D (some k) ⊆ V' k.1.1 := fun k => (hrb' k.1).trans (hB'V k.1.1)
  have hDd : Pairwise fun j k => Disjoint (D j) (D k) := by
    rintro (_ | k) (_ | k') hne
    · exact absurd rfl hne
    · exact ((hVD' _).mono_left (hDV k')).symm
    · exact (hVD' _).mono_left (hDV k)
    · by_cases e : k.1.1 = k'.1.1
      · obtain ⟨⟨j, b⟩, hk⟩ := k
        obtain ⟨⟨j', b'⟩, hk'⟩ := k'
        obtain rfl : j = j' := e
        cases b <;> cases b'
        · exact absurd rfl hne
        · exact hη'd j (hk'.resolve_left (by simp))
        · exact (hη'd j (hk.resolve_left (by simp))).symm
        · exact absurd rfl hne
      · exact (hVd' e).mono (hDV k) (hDV k')
  obtain ⟨Λ, hΛ, hΛe⟩ := exists_log_glue F.isClosed_level (O := O) (D := D)
    (fun k => k.rec hOD₂ fun k => image_mono (Set.prod_mono Ioo_subset_Icc_self
      Ioo_subset_Icc_self))
    (fun k => hlev ▸ k.rec (hD₂.trans inter_subset_left) fun k => (hrb' k.1).trans (hbl' k.1))
    (fun k => k.rec hD₂c fun k => hrc' k.1)
    (fun k => hlev ▸ k.rec ⟨U₂, hU₂, hUe₂⟩ fun k => ⟨U' k.1, hU' k.1, hUe' k.1⟩)
    (fun k => k.rec hD₂p fun k => hrp' k.1) (fun k => k.rec hD₂n fun k => hrn' k.1) hDd
    (fun k => k.rec hD₂log fun k => hrlog' k.1) hρc hρ0
    (h := fun q => h₂ q - h₁ q - Λ₀ q) (hOU ▸ hlev ▸ (hh₂.sub (hh₁.mono h21)).sub hΛ₀)
    (hOU ▸ hlev ▸ hρP)
  -- lifts with equal transition factors
  set c₁ : M → ℂ := fun q => A₁ q * Complex.exp (-Λ q)
  have hc₁ : ContinuousOn c₁ F.below :=
    hA₁.mul (Complex.continuous_exp.comp hΛ.neg).continuousOn
  have hmul0 : ∀ {c : ℂ} {s : ℂ × ℂ}, c ≠ 0 → s ≠ 0 → ((c * s.1, c * s.2) : ℂ × ℂ) ≠ 0 :=
    fun hc hs e => hs (Prod.ext ((mul_eq_zero.1 (congrArg Prod.fst e)).resolve_left hc)
      ((mul_eq_zero.1 (congrArg Prod.snd e)).resolve_left hc))
  have hc₁0 : ∀ q ∈ F.below, c₁ q ≠ 0 := fun q hq =>
    mul_ne_zero (hA₁0 q hq) (Complex.exp_ne_zero _)
  refine mk_eq_mk_of_lifts he hu hu' F.isClosed_below G.isClosed_below (hFb ▸ hGb ▸ hH)
    (s₁ := fun q => (c₁ q * (s₁ q).1, c₁ q * (s₁ q).2))
    (s₂ := fun q => (A₂ q * (s₂ q).1, A₂ q * (s₂ q).2)) (s₁' := t₁) (s₂' := t₂)
    ((hc₁.mul hs₁.fst).prodMk (hc₁.mul hs₁.snd)) ((hA₂.mul hs₂.fst).prodMk (hA₂.mul hs₂.snd))
    ht₁ ht₂ (fun q hq => ⟨(hs₁p q hq).1.mul _, hmul0 (hc₁0 q hq) (hs₁p q hq).2⟩)
    (fun q hq => ⟨(hs₂p q hq).1.mul _, hmul0 (hA₂0 q hq) (hs₂p q hq).2⟩)
    ht₁p ht₂p fun q hq => ?_
  have hl : q ∈ F.level := hFl ▸ ⟨hFb ▸ hq.1, hGb ▸ hq.2⟩
  show spinorFactor (c₁ q * (s₁ q).1, c₁ q * (s₁ q).2) (A₂ q * (s₂ q).1, A₂ q * (s₂ q).2) = φ' q
  have := hA₁0 q hq.1; have := hA₂0 q hq.2; have := hφ0 q hl; have := hφ0' q hl
  have hc := hc₁0 q hq.1
  have hval : A₂ q * φ q / c₁ q = φ' q := by
    simp only [c₁, Complex.exp_neg, hΛe q hl, ρ]
    field_simp
  rw [hφe q hl, show ((A₂ q * (φ q * (s₁ q).1), A₂ q * (φ q * (s₁ q).2)) : ℂ × ℂ) =
      ((A₂ q * φ q / c₁ q) * (c₁ q * (s₁ q).1), (A₂ q * φ q / c₁ q) * (c₁ q * (s₁ q).2)) by
    field_simp]
  rw [hval]
  exact spinorFactor_mul (hmul0 hc (hs₁p q hq.1).2) _

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass
