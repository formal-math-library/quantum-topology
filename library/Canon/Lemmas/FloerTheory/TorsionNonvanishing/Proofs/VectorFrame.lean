/-
Frames for winding all periodic domains with a point of given values.
-/
import Canon.Lemmas.FloerTheory.InfinityLarge.Proofs.FarAdmissible
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Joined
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.Admissibility
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.EvenSystem
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.FrameExists
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.ThetaShiftExists
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.BoundaryConstant
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PointSystems

/-!
# Frames with a point of given values

Let a functional on the jumps across the lower circles be zero on all but the last and one other of
the periodic domains that span those of two systems of attaching circles.  The upper circles are
wound in a frame until, at suitable tips of these two directions, the values of the periodic domains
differ by the functional.  The near circles of the dual bands are dual to the wound circles, so
these have a frame with one tip as its basepoint, and the other tip is joined to it off the bands.

See more: Ozsváth and Szabó, *Holomorphic disks and three-manifold invariants: properties and
applications*, Section 10.

## Main results

* `FloerTheory.TorsionNonvanishing.WindFrame.isDualPair_family`: the near circles.
* `FloerTheory.TorsionNonvanishing.exists_windFrame_of_vector`: the frame.
-/

open scoped Manifold ContDiff Topology Real Matrix
open Set Function Filter HeegaardFloer Manifold3 FloerAnalysis
open FloerTheory.GradingAgreement
open FloerAnalysis.MOV (BoundsDiscIn)

noncomputable section

namespace FloerTheory.TorsionNonvanishing

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d k : ℕ}

/-- **The jumps of a combination** of functions across the circles of a family are the combination
of their jumps. -/
theorem jumps_eq_sum {ι : Type*} [Fintype ι] {a b : Fin d → Circle → S} {z z' : S}
    (ha : IsAttachingFamily a z) (hb : IsAttachingFamily b z') (hab : IsTransversePair a b)
    {f : S → ℤ} {P : ι → S → ℤ} {e : ℤ} {m : ι → ℤ}
    (hf : ∀ p ∉ circleSet a ∪ circleSet b, f p = e + ∑ q, m q * P q p) {r : Fin d → ℤ}
    {x : ι → Fin d → ℤ}
    (hr : ∀ i θ, a i (Circle.exp θ) ∉ circleSet b → HasJump f (a i) θ (r i))
    (hx : ∀ q i θ, a i (Circle.exp θ) ∉ circleSet b → HasJump (P q) (a i) θ (x q i)) :
    r = ∑ q, m q • x q := by
  funext i
  obtain ⟨θ, hθ⟩ := DomainDetermines.exists_angle_notMem ha.isCurveFamily hb.isCurveFamily
    hab.crosses i
  have hθ' : a i (Circle.exp θ) ∉ circleSet b := fun h =>
    let ⟨j, hj⟩ := mem_iUnion.1 h
    hθ j hj
  refine (hr i θ hθ').unique ?_
  filter_upwards [eventually_all.2 fun q => hx q i θ hθ',
    Stab.eventually_sidePoint_mem_offCurves ha.isCurveFamily hb.isCurveFamily hθ] with ε hε ho
  rw [hf _ ho.1, hf _ ho.2, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_apply]
  exact Finset.sum_congr rfl fun q _ => by rw [← mul_sub, hε q, Pi.smul_apply, smul_eq_mul]

namespace WindFrame

/-- **The jumps of the periodic domains of a frame** across the lower circles are multiples of those
of periodic domains that jump each across one of the wound circles alone. -/
theorem exists_jumps_eq_smul (F : WindFrame S d k) {b : Fin d → Circle → S}
    (hb : IsAttachingFamily b F.z) (hab : IsTransversePair F.lower b)
    (hcore : ∀ j, range (F.core j) = range (b j)) {P : Fin k → S → ℤ}
    (hP : ∀ q, IsPeriodicDomain univ (circleSet F.lower) (circleSet b) {F.z} (P q))
    (hjump : ∀ p q θ, b (F.idx p) (Circle.exp θ) ∉ circleSet F.lower →
      HasJump (P q) (b (F.idx p)) θ (if p = q then 1 else 0))
    (hspan : ∀ f : S → ℤ, IsPeriodicDomain univ (circleSet F.lower) (circleSet b) {F.z} f →
      ∃ c : Fin k → ℤ, ∀ x ∉ circleSet F.lower ∪ circleSet b, f x = ∑ q, c q * P q x)
    {q : Fin k} {x : Fin d → ℤ} (hx : ∀ i θ, F.lower i (Circle.exp θ) ∉ circleSet F.core →
      HasJump (F.periodic q) (F.lower i) θ (x i)) :
    ∃ (y : Fin d → ℤ) (s : ℤ), x = s • y ∧ ∀ i θ, F.lower i (Circle.exp θ) ∉ circleSet b →
      HasJump (P q) (F.lower i) θ (y i) := by
  classical
  have := F.isOfType.compactSpace
  have ha := F.isAttachingFamily_lower F.z_notMem_lower
  obtain ⟨hc, hlc⟩ := F.isAttachingFamily_core
  have hcs : circleSet F.core = circleSet b := iUnion_congr hcore
  choose y y' hyn hyj hyj' _ using fun p => exists_null_jumps F.isOfType ha hb hab (hP p)
  obtain ⟨x', x'', hxn, hxj, -, hxi⟩ := F.exists_frame_jumps
  choose s _ hs using fun j => exists_sign_degree_comp
    (γ := ⟨b j, (hb.1 j).isEmbedding.continuous⟩)
    (δ := ⟨F.core j, (hc.1 j).isEmbedding.continuous⟩)
    (hb.1 j).isEmbedding.injective (hc.1 j).isEmbedding.injective (hcore j)
  obtain ⟨m, hm⟩ := hspan (F.periodic q) (hcs ▸ F.isPeriodicDomain q)
  have fa := ha.isCurveFamily
  have fb := hb.isCurveFamily
  have hx' : x = ∑ p, m p • y p :=
    jumps_eq_sum (e := 0) ha hb hab (by simpa using hm) (hcs ▸ hx) hyj
  have hxx : x' q = x := by
    simpa using jumps_eq_sum (ι := Unit) (e := 0) (m := 1) ha hc hlc (by simp) (hxj q) fun _ => hx
  have hyi (p r : Fin k) : y' r (F.idx p) = if p = r then 1 else 0 := by
    obtain ⟨θ, hθ⟩ := DomainDetermines.exists_angle_notMem fb fa (isTransversePair_comm hab).crosses
      (F.idx p)
    have hθ' : b (F.idx p) (Circle.exp θ) ∉ circleSet F.lower := fun h =>
      let ⟨j, hj⟩ := mem_iUnion.1 h
      hθ j hj
    exact (hyj' r _ θ hθ').unique (hjump p r θ hθ')
  have hm' (p : Fin k) : m p = if p = q then -s (F.idx p) else 0 := by
    obtain ⟨u, hu⟩ := exists_degree_eq F.isOfType hb (Pi.single (F.idx p) 1)
    set A : Fin d → ℤ := fun i => Circle.degree (u.comp ⟨F.lower i, fa.continuous i⟩)
    have h₁ (r : Fin k) : ∑ i, y r i * A i = -if p = r then 1 else 0 := by
      have h := hyn r u
      simp only [hu, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, hyi] at h
      exact eq_neg_of_add_eq_zero_left h
    have h₂ : ∑ i, x i * A i = if p = q then s (F.idx p) else 0 := by
      have h := hxn q u
      simp only [hs, hu, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, hxi, hxx] at h
      refine (eq_neg_of_add_eq_zero_left h).trans ?_
      split_ifs <;> simp
    have h₃ : ∑ i, x i * A i = -m p := by
      simp only [hx', Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, h₁]
      simp
    rw [← neg_eq_iff_eq_neg.2 h₃, h₂]
    split_ifs <;> simp
  refine ⟨y q, -s (F.idx q), ?_, hyj q⟩
  rw [hx', Finset.sum_eq_single q (fun p _ hp => by rw [hm', if_neg hp, zero_smul]) (by simp), hm',
    if_pos rfl]

variable {F : WindFrame S d k} {n : ℤ}

/-- **Points at a level**: in each direction a winding has, for each level up to the number of its
turns, a point off all circles where its periodic domains have the opposite of the multiple of their
exponent by this level. -/
theorem IsWinding.exists_levelPoint {h : Fin d → ℝ → ℝ} (hw : F.IsWinding n h) (i : Fin k) {l : ℤ}
    (hl : |l| ≤ |n|) : ∃ p : S, (∀ A, p ∉ circleSet F.lower ∪ circleSet (F.family A n h)) ∧
      ∀ f, IsPeriodicDomain univ (circleSet F.lower) (circleSet (F.family .univ n h)) {F.z} f →
        f p = -(l * F.exponent f i) := by
  rcases eq_or_ne l 0 with rfl | h0
  · exact ⟨F.z, hw.z_notMem, fun f hf => by rw [hf.2.1 _ (mem_singleton _), zero_mul, neg_zero]⟩
  · exact ⟨F.tipPoint n l i, fun A => hw.tipPoint_notMem A i l hl (Or.inr h0),
      fun f hf => hw.apply_tipPoint hf (Finset.mem_univ i) hl⟩

/-- The shifts of the winding that does not move the circles exist. -/
theorem exists_isThetaShift_zero (F : WindFrame S d k) (n : ℤ) (j : Fin k) :
    ∃ η ψ, F.IsThetaShift Finset.univ j n 0 η ψ := by
  obtain ⟨δ, hδ, hw⟩ := F.exists_isWinding n
  have h0 : IsFlatTranslate 0 (0 : Fin d → ℝ → ℝ) := fun _ =>
    ⟨contDiff_const, fun _ => rfl, fun _ => by simp⟩
  obtain ⟨ψ, hψ⟩ := (hw 0 (h0.mono hδ.le)).isSmallTranslate.exists_phase Finset.univ
  obtain ⟨η, hη⟩ := (eventually_isThetaShift hw hδ h0 (Finset.mem_univ j) hψ).exists
  exact ⟨η, ψ, hη.1⟩

/-- **The dual circles of a winding**: the near circles of the dual bands meet each the wound circle
of their direction once, off the lower circles. -/
theorem isDualPair_family (F : WindFrame S d k) (n : ℤ) :
    IsDualPair (F.family Finset.univ n 0 ∘ F.idx) (F.family ∅ n 0 ∘ F.idx) ∧
      (∀ i, ∀ j ∉ range F.idx,
        Disjoint (range (F.family Finset.univ n 0 j)) (range (F.family ∅ n 0 (F.idx i)))) ∧
      Disjoint (circleSet F.lower ∩ circleSet (F.family Finset.univ n 0))
        (circleSet (F.family ∅ n 0 ∘ F.idx)) := by
  choose η ψ hs using F.exists_isThetaShift_zero n
  have he (j : Fin k) : F.family ∅ n 0 (F.idx j) =
      F.family (Finset.univ.erase j) n (F.shiftHeights j 0 (η j) (ψ j)) (F.idx j) := by
    rw [family, family, F.windBand_of_notMem n (Finset.notMem_empty j),
      F.windBand_of_notMem n (Finset.notMem_erase j _), F.shiftHeights_idx]
    rfl
  refine ⟨⟨fun i j hij => ?_, fun i => ?_, fun i j s t e => ?_⟩, fun i j hj => ?_, ?_⟩
  · rw [comp_apply, comp_apply, he, disjoint_left]
    exact fun x hx hx' => hij (F.idx.injective ((hs j).eq_or_eq_of_mem hx hx').1.symm)
  · refine ⟨F.dual i (F.windAngle n 0 i (-3 / 4), -3 / 4), eq_singleton_iff_unique_mem.2
      ⟨⟨((hs i).small.dual_mem_family_iff (hs i).mem (p := (F.windAngle n 0 i (-3 / 4), -3 / 4))
        (by norm_num)).2 ⟨0, by simp⟩, ?_⟩, fun x hx => ?_⟩⟩
    · rw [comp_apply, he]
      exact ⟨_, (hs i).erase_idx_exp _⟩
    · rw [comp_apply, comp_apply, he] at hx
      obtain ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩ := (hs i).eq_or_eq_of_mem hx.1 hx.2
      exacts [h, (h rfl).elim]
  · rw [comp_apply, comp_apply, he] at e ⊢
    exact isTransversePair_of_crosses (hs j).crosses _ _ s t e
  · rw [he, disjoint_left]
    exact fun x hx hx' => hj ⟨i, ((hs i).eq_or_eq_of_mem hx hx').1⟩
  · rw [disjoint_left]
    rintro x ⟨hxa, hxb⟩ hx
    obtain ⟨l, hl⟩ := mem_iUnion.1 hxb
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    rw [comp_apply, he] at hj
    exact (hs j).notMem_lower_of_mem hl hj hxa

end WindFrame

/-- **Frames with a point of given values**: a frame and a joined point where the periodic domains
have the opposite of a given combination of their jumps across the lower circles. -/
theorem exists_windFrame_of_vector (hS : _root_.Surface.IsOfType S d 0 0)
    {a b : Fin d → Circle → S} {z : S} (ha : IsAttachingFamily a z) (hb : IsAttachingFamily b z)
    (hab : IsTransversePair a b) (idx : Fin (k + 1) ↪ Fin d) {P : Fin (k + 1) → S → ℤ}
    (hP : ∀ q, IsPeriodicDomain univ (circleSet a) (circleSet b) {z} (P q))
    (hjump : ∀ p q θ, b (idx p) (Circle.exp θ) ∉ circleSet a →
      HasJump (P q) (b (idx p)) θ (if p = q then 1 else 0))
    (hspan : ∀ f : S → ℤ, IsPeriodicDomain univ (circleSet a) (circleSet b) {z} f →
      ∃ c : Fin (k + 1) → ℤ, ∀ x ∉ circleSet a ∪ circleSet b, f x = ∑ q, c q * P q x)
    {μ : Fin (k + 1) → Circle → S}
    (hμ : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (μ i))
    (hμd : Pairwise (onFun Disjoint (range ∘ μ))) (hd : IsDualPair (b ∘ idx) μ)
    (hbμ : ∀ i, ∀ j ∉ range idx, Disjoint (range (b j)) (range (μ i))) (hμz : z ∉ circleSet μ)
    (hμab : Disjoint (circleSet a ∩ circleSet b) (circleSet μ)) {v : Fin d → ℤ}
    {c : Fin (k + 1) → ℤ} (hc : ∀ i j : Fin k, c i.castSucc ≠ 0 → c j.castSucc ≠ 0 → i = j)
    (hcv : ∀ q x, (∀ i θ, a i (Circle.exp θ) ∉ circleSet b → HasJump (P q) (a i) θ (x i)) →
      x ⬝ᵥ v = c q) :
    ∃ (F : WindFrame S d (k + 1)) (w : S), F.lower = a ∧ F.idx = idx ∧ F.IsJoined w ∧
      (∀ q x, (∀ i θ, F.lower i (Circle.exp θ) ∉ circleSet F.core →
        HasJump (F.periodic q) (F.lower i) θ (x i)) → F.periodic q w = -(x ⬝ᵥ v)) ∧
      (∀ (M : Type) [TopologicalSpace M] [T2Space M] (ι : S → M) (T : Set M),
        Topology.IsEmbedding ι → range ι ⊆ T → ∀ j, BoundsDiscIn T (ι ∘ b j) →
          BoundsDiscIn T (ι ∘ F.core j)) ∧
      ∃ f : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S, Manifold.IsSmoothlyIsotopicRefl f ∧
        f '' range (μ (Fin.last k)) = range fun s => F.dual (Fin.last k) (s, -3 / 4) := by
  classical
  have := hS.connectedSpace
  have := hS.compactSpace
  obtain ⟨F, rfl, rfl, rfl, hcore, -, hF⟩ := exists_windFrame_of_dual hS ha hb hab idx hP hjump
    hspan hμ hμd hd hbμ hμz hμab ha.2.2.2 hb.2.2.2 hμz
  -- the jumps of the periodic domains of the first frame
  obtain ⟨x₀, -, -, hx₀, -⟩ := F.exists_frame_jumps
  set c' : Fin (k + 1) → ℤ := fun q => x₀ q ⬝ᵥ v
  have hcc' {q : Fin (k + 1)} (h : c' q ≠ 0) : c q ≠ 0 := by
    obtain ⟨y, s, hs, hy⟩ := F.exists_jumps_eq_smul hb hab hcore hP hjump hspan (hx₀ q)
    refine right_ne_zero_of_mul (a := s) ?_
    rwa [← hcv q y hy, ← smul_eq_mul, ← smul_dotProduct, ← hs]
  obtain ⟨i, l, hl⟩ : ∃ (i : Fin (k + 1)) (l : ℤ), |l| ≤ ∑ q, |c' q| ∧ ∀ e : Fin (k + 1) → ℤ,
      ∑ q, e q * c' q = e i * l + e (Fin.last k) * c' (Fin.last k) := by
    by_cases h : ∃ i : Fin k, c' i.castSucc ≠ 0
    · obtain ⟨i, hi⟩ := h
      refine ⟨i.castSucc, c' i.castSucc, Finset.single_le_sum (f := fun q => |c' q|)
        (fun q _ => abs_nonneg _) (Finset.mem_univ _), fun e => ?_⟩
      rw [Fin.sum_univ_castSucc, Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)]
      rw [not_not.1 fun h => hj (hc j i (hcc' h) (hcc' hi)), mul_zero]
    · push Not at h
      exact ⟨Fin.last k, 0, by simpa using Finset.sum_nonneg fun q _ => abs_nonneg (c' q),
        fun e => by simp [Fin.sum_univ_castSucc, h]⟩
  set n := ∑ q, |c' q| with hn
  obtain ⟨δ, hδ, hw⟩ := F.exists_isWinding n
  replace hw := hw 0 fun _ => ⟨contDiff_const, fun _ => rfl, fun _ => by simp [hδ.le]⟩
  obtain ⟨w, hwA, hwf⟩ := hw.exists_levelPoint i (l := l) (hl.1.trans (le_abs_self n))
  obtain ⟨z, hzA, hzf⟩ := hw.exists_levelPoint (Fin.last k) (l := -c' (Fin.last k)) (by
    rw [abs_neg]
    exact (Finset.single_le_sum (f := fun q => |c' q|) (fun q _ => abs_nonneg _)
      (Finset.mem_univ _)).trans (le_abs_self n))
  set B := F.family Finset.univ n 0
  have hBw : w ∉ circleSet B := fun h => hwA _ (Or.inr h)
  have hBz : z ∉ circleSet B := fun h => hzA _ (Or.inr h)
  have hB := hw.isAttachingFamily Finset.univ
  have hBa : IsTransversePair F.lower B :=
    isTransversePair_of_crosses (hw.isSmallTranslate.crosses_lower_family Finset.univ)
  obtain ⟨P', x, y, hP', -, hsp, hj, hfr⟩ := hw.exists_periodicBasis Finset.univ
  have hx (q : Fin (k + 1)) : x q ⬝ᵥ v = c' q := congrArg (· ⬝ᵥ v) <| by
    simpa using jumps_eq_sum (ι := Unit) (e := 0) (m := 1) ha F.isAttachingFamily_core.1
      F.isAttachingFamily_core.2 (by simp) (fun i θ => ((hfr q).2 i θ).1) fun _ => hx₀ q
  -- the values of a periodic domain at the two points
  have key {f : S → ℤ} (hf : IsPeriodicDomain univ (circleSet F.lower) (circleSet B) {z} f)
      {r : Fin d → ℤ} (hr : ∀ i θ, F.lower i (Circle.exp θ) ∉ circleSet B →
        HasJump f (F.lower i) θ (r i)) : f w = -(r ⬝ᵥ v) := by
    have hg := InfinityLarge.isPeriodicDomain_sub_const hf (p := F.z)
    have hrx := jumps_eq_sum (e := f F.z) ha hB hBa
      (fun p hp => (sub_eq_iff_eq_add'.1 (hsp _ hg p hp))) hr
      fun q i θ hθ => (hj q (Finset.mem_univ q) i θ).1 hθ
    have h₁ := hwf _ hg
    have h₂ := hzf _ hg
    have h₃ := hf.2.1 _ (mem_singleton z)
    simp only [hrx, sum_dotProduct, smul_dotProduct, hx, smul_eq_mul, hl.2] at h₁ h₂ ⊢
    linarith
  -- the second frame
  obtain ⟨hd', hbμ', hab'⟩ := F.isDualPair_family n
  have hμB := hw.isAttachingFamily ∅
  have hoff {p : S} (hp : ∀ A, p ∉ circleSet F.lower ∪ circleSet (F.family A n 0)) :
      p ∉ circleSet (F.family ∅ n 0 ∘ F.idx) := fun h =>
    hp ∅ (Or.inr (let ⟨i, hi⟩ := mem_iUnion.1 h; mem_iUnion.2 ⟨F.idx i, hi⟩))
  obtain ⟨G, hGl, hGz, hGi, hGc, hGw, hG⟩ := exists_windFrame_of_dual hS
    (F.isAttachingFamily_lower fun h => hzA ∅ (Or.inl h)) ⟨hB.1, hB.2.1, hB.2.2.1, hBz⟩ hBa F.idx
    (P := fun q p => -1 * (P' q p - P' q z))
    (fun q => isPeriodicDomain_mul
      (InfinityLarge.isPeriodicDomain_sub_const (hP' q (Finset.mem_univ q))) (-1))
    (fun p q θ hθ => by
      filter_upwards [(hj q (Finset.mem_univ q) (F.idx p) θ).2 hθ] with ε hε
      rw [(hfr q).1 p] at hε
      split_ifs at hε ⊢ <;> linarith)
    (fun f hf => ⟨fun q => -F.exponent (fun p => f p - f F.z) q, fun p hp => by
      have hg := hsp _ (InfinityLarge.isPeriodicDomain_sub_const hf (p := F.z))
      have h₁ := hg p hp
      have h₂ := hg z (hzA _)
      have h₃ := hf.2.1 _ (mem_singleton z)
      have e (m s t : ℤ) : -m * (-1 * (s - t)) = m * s - m * t := by ring
      simp only [e, Finset.sum_sub_distrib]
      linarith⟩) (μ := F.family ∅ n 0 ∘ F.idx) (fun i => hμB.1 _)
    (fun i j hij => hμB.2.1 (F.idx.injective.ne hij)) hd' hbμ' (hoff hzA) hab'
    (w := w) (fun h => hwA ∅ (Or.inl h)) hBw (hoff hwA)
  refine ⟨G, w, hGl, hGi, hGw, fun q r hr => ?_, fun M _ _ ι T hι hT j hbj => ?_, ?_⟩
  · have hGB : circleSet G.core = circleSet B := iUnion_congr hGc
    rw [hGl, hGB] at hr
    refine key ?_ hr
    rw [← hGB, ← hGz, ← hGl]
    exact G.isPeriodicDomain q
  · have hι' := hι.continuous
    have hFc := F.isAttachingFamily_core.1
    have hGc' := G.isAttachingFamily_core.1
    obtain ⟨H, hH, h₀, h₁⟩ := F.exists_homotopy_family Finset.univ n (h := 0)
      (fun _ => continuous_const) (fun _ _ => rfl) j
    have hd₁ := MOV.exists_disc_of_range_eq (hι.comp (hb.1 j).isEmbedding)
      (hι'.comp (hFc.1 j).isEmbedding.continuous) (by
        rw [range_comp, range_comp, hcore]) hbj
    have hd₂ := MOV.exists_disc_of_homotopy (A := T) (G := fun p => ι (H p)) (hι'.comp hH)
      (fun t _ u => hT (mem_range_self _)) (by
        simp only [h₀, F.family_univ_zero]
        exact hd₁)
    refine MOV.exists_disc_of_range_eq (hι.comp (hB.1 j).isEmbedding)
      (hι'.comp (hGc'.1 j).isEmbedding.continuous) (by
        rw [range_comp, range_comp, hGc]) ?_
    simp only [h₁] at hd₂
    exact hd₂
  · obtain ⟨f, hf, hfμ⟩ := hF (Fin.last k) (-3 / 4) (by norm_num)
    obtain ⟨g, hg, hgμ⟩ := hG (Fin.last k) (-3 / 4) (by norm_num)
    refine ⟨f.trans g, hf.trans hg, (image_image g f _).symm.trans ?_⟩
    rw [hfμ, ← hgμ, ← Circle.exp_surjective.range_comp]
    refine congrArg (g '' range ·) (funext fun s => ?_)
    rw [comp_apply, comp_apply, F.family_exp ∅ n (fun _ => rfl),
      F.windBand_of_notMem n (Finset.notMem_empty _), WindFrame.nearBand, subBand]
    simp

end FloerTheory.TorsionNonvanishing

end
