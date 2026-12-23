/-
Every labelled filling of the product of two spheres has the class of one with a normal filling.
-/
import Canon.Lemmas.Lasagna.SphereSquare.Position.Combine
import Canon.Lemmas.Lasagna.SphereSquare.Position.Ends
import Canon.Lemmas.Lasagna.SphereSquare.Position.Shrink
import Canon.Lemmas.Lasagna.SphereSquare.Position.Straight

/-!
# General position

A labelled filling of `S² × S²` is moved by an ambient isotopy to one whose filling is normal:
the balls are carried off the spheres at infinity, the surface is made transverse to them and
straight near them, and a large radius is chosen.  So its class and bidegree are those of a
normal one.

## Main results

* `Lasagna.SphereSquare.exists_isFixingIsotopy_normal`: the moves of a transverse surface.
* `Lasagna.SphereSquare.exists_isNormalFilling_mk_eq`: every filling has the class of a normal
  one.
-/

open scoped Manifold ContDiff Topology
open Set Metric Function Filter Module Bundle

noncomputable section

namespace Lasagna.SphereSquare

/-- Three-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)
/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The model of the product of two spheres. -/
private abbrev I4 : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
    (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) :=
  (𝓡 2).prod (𝓡 2)

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S]

/-- **A transverse surface made straight near the spheres at infinity.**  An isotopy moves it so
that outside a large bidisc it consists of flat discs with constant fields, and leaves a given
compact set off the spheres inside the bidisc. -/
theorem exists_isFixingIsotopy_normal (oS : Manifold.Orientation (𝓡∂ 2) S) {j : S → S2 × S2}
    (hj : ContMDiff (𝓡∂ 2) I4 ∞ j) (hji : Injective j) {ν : S → TangentBundle I4 (S2 × S2)}
    (hν : ContMDiff (𝓡∂ 2) (I4).tangent ∞ ν) (hνp : ∀ x, (ν x).proj = j x)
    (hνt : ∀ x (a : TangentSpace (𝓡∂ 2) x), ν x ≠ ⟨j x, mfderiv (𝓡∂ 2) I4 j x a⟩)
    {K : Set (S2 × S2)} (hK : IsCompact K) (hKC : Disjoint K (fibreEnd ∪ sectionEnd))
    (hfin : {s | j s ∈ fibreEnd ∪ sectionEnd}.Finite)
    (hint : ∀ s, j s ∈ fibreEnd ∪ sectionEnd → (𝓡∂ 2).IsInteriorPoint s)
    (hfib : ∀ s, j s ∈ fibreEnd → j s ∉ sectionEnd ∧
      Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E3) (fun x => fibreValue (j x)) s))
    (hsec : ∀ s, j s ∈ sectionEnd →
      Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E3) (fun x => sectionValue (j x)) s)) :
    ∃ (ψ : ℝ → (S2 × S2) ≃ₘ^∞⟮I4, I4⟯ (S2 × S2)) (k₁ k₂ : ℕ) (D : EndData k₁ k₂),
      IsFixingIsotopy ψ ∧
      ψ 1 '' K ⊆ plainChart '' {z | ‖z.1‖ < D.radius ∧ ‖z.2‖ < D.radius} ∧
      ψ 1 '' range j \ plainChart '' {z | ‖z.1‖ ≤ D.radius ∧ ‖z.2‖ ≤ D.radius} =
        (⋃ a, fibreEndChart '' D.fibreDisc a) ∪ ⋃ b, sectionEndChart '' D.antidiagDisc b ∧
      (∀ a, ∀ z ∈ D.fibreDisc a, ∃ x,
        tangentMap I4 I4 (ψ 1) (ν x) =
          tangentMap 𝓘(ℝ, ℂ × ℂ) I4 fibreEndChart ⟨z, ((0, D.fibreVec a) : ℂ × ℂ)⟩ ∧
        ∃ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) x),
          b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) x)
            (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oS.toFun x) ∧
          tangentMap I4 I4 (ψ 1) ⟨j x, mfderiv (𝓡∂ 2) I4 j x (b 0)⟩ =
            tangentMap 𝓘(ℝ, ℂ × ℂ) I4 fibreEndChart ⟨z, ((1, 0) : ℂ × ℂ)⟩ ∧
          tangentMap I4 I4 (ψ 1) ⟨j x, mfderiv (𝓡∂ 2) I4 j x (b 1)⟩ =
            tangentMap 𝓘(ℝ, ℂ × ℂ) I4 fibreEndChart
              ⟨z, (((D.fibreSign a : ℂ) * Complex.I, 0) : ℂ × ℂ)⟩) ∧
      ∀ a, ∀ z ∈ D.antidiagDisc a, ∃ x,
        tangentMap I4 I4 (ψ 1) (ν x) =
          tangentMap 𝓘(ℝ, ℂ × ℂ) I4 sectionEndChart ⟨z, ((D.antidiagVec a, 0) : ℂ × ℂ)⟩ ∧
        ∃ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) x),
          b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) x)
            (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oS.toFun x) ∧
          tangentMap I4 I4 (ψ 1) ⟨j x, mfderiv (𝓡∂ 2) I4 j x (b 0)⟩ =
            tangentMap 𝓘(ℝ, ℂ × ℂ) I4 sectionEndChart ⟨z, ((0, 1) : ℂ × ℂ)⟩ ∧
          tangentMap I4 I4 (ψ 1) ⟨j x, mfderiv (𝓡∂ 2) I4 j x (b 1)⟩ =
            tangentMap 𝓘(ℝ, ℂ × ℂ) I4 sectionEndChart
              ⟨z, ((0, (D.antidiagSign a : ℂ) * Complex.I) : ℂ × ℂ)⟩ := by
  classical
  let Z₁ : Type _ := {s : S // j s ∈ fibreEnd}
  let Z₂ : Type _ := {s : S // j s ∈ sectionEnd}
  have : Finite Z₁ := (hfin.subset fun s hs => Or.inl hs).to_subtype
  have : Finite Z₂ := (hfin.subset fun s hs => Or.inr hs).to_subtype
  have : Fintype Z₁ := Fintype.ofFinite _
  have : Fintype Z₂ := Fintype.ofFinite _
  obtain ⟨U, hU, hUd⟩ := (hfin.image j).t2_separation
  have hfc : IsClosed fibreEnd := isClosed_eq continuous_fst continuous_const
  have hsc : IsClosed sectionEnd := isClosed_eq continuous_snd continuous_fst.neg
  let N₁ : Z₁ → Set (S2 × S2) := fun a => U (j a.1) ∩ (K ∪ sectionEnd)ᶜ
  let N₂ : Z₂ → Set (S2 × S2) := fun a => U (j a.1) ∩ (K ∪ fibreEnd)ᶜ
  have hN₁ : ∀ a : Z₁, IsOpen (N₁ a) ∧ j a.1 ∈ N₁ a := fun a =>
    ⟨(hU _).2.inter (hK.isClosed.union hsc).isOpen_compl, (hU _).1,
      fun h => h.elim (fun h => disjoint_left.1 hKC h (Or.inl a.2)) (hfib _ a.2).1⟩
  have hN₂ : ∀ a : Z₂, IsOpen (N₂ a) ∧ j a.1 ∈ N₂ a := fun a =>
    ⟨(hU _).2.inter (hK.isClosed.union hfc).isOpen_compl, (hU _).1,
      fun h => h.elim (fun h => disjoint_left.1 hKC h (Or.inr a.2))
        fun h => (hfib _ h).1 a.2⟩
  choose θ₁ w₁ c₁ ρ₁ ε₁ G₁ hθ₁ hoff₁ hρ₁ hρw₁ hc₁ hε₁ hw₁ hGo₁ hGN₁ hdG₁ hcr₁ hG₁ hdisc₁ using
    fun a : Z₁ => exists_isFixingIsotopy_straight oS hj hji hν hνp hνt
      (q := fibreEndChart) isLocalDiffeomorph_fibreEndChart fibreEndChart_injective
      contMDiff_fibreValue (fun p => fibreValue_eq_zero.trans fibreEndChart_mem_fibreEnd)
      (hint _ (Or.inl a.2)) (exists_fibreEndChart_eq a.2 (hfib _ a.2).1)
      (fibreValue_eq_zero.2 a.2) (hfib _ a.2).2 (hN₁ a).1 (hN₁ a).2
  choose θ₂ w₂ c₂ ρ₂ ε₂ G₂ hθ₂ hoff₂ hρ₂ hρw₂ hc₂ hε₂ hw₂ hGo₂ hGN₂ hdG₂ hcr₂ hG₂ hdisc₂ using
    fun a : Z₂ => exists_isFixingIsotopy_straight oS hj hji hν hνp hνt
      (q := sectionEndChartSwap) isLocalDiffeomorph_sectionEndChartSwap
      sectionEndChartSwap_injective contMDiff_sectionValue
      (fun p => sectionValue_eq_zero.trans sectionEndChart_mem_sectionEnd)
      (hint _ (Or.inr a.2))
      (by
        obtain ⟨p, hp⟩ := exists_sectionEndChart_eq a.2 fun h => (hfib _ h).1 a.2
        exact ⟨(p.2, p.1), hp⟩)
      (sectionValue_eq_zero.2 a.2) (hsec _ a.2) (hN₂ a).1 (hN₂ a).2
  let N : Z₁ ⊕ Z₂ → Set (S2 × S2) := Sum.elim N₁ N₂
  let θ : Z₁ ⊕ Z₂ → ℝ → (S2 × S2) ≃ₘ^∞⟮I4, I4⟯ (S2 × S2) := Sum.elim θ₁ θ₂
  let P : Z₁ ⊕ Z₂ → S := Sum.elim (fun a => a.1) fun a => a.1
  have hP : Injective P := by
    rintro (a | a) (b | b) h <;> simp only [P, Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact ((hfib _ a.2).1 (h ▸ b.2)).elim
    · exact ((hfib _ b.2).1 (h ▸ a.2)).elim
    · exact congrArg Sum.inr (Subtype.ext h)
  have hNU : ∀ i, N i ⊆ U (j (P i)) := by rintro (a | a) <;> exact inter_subset_left
  have hPmem : ∀ i, j (P i) ∈ j '' {s | j s ∈ fibreEnd ∪ sectionEnd} := by
    rintro (a | a)
    · exact ⟨a.1, Or.inl a.2, rfl⟩
    · exact ⟨a.1, Or.inr a.2, rfl⟩
  have hNd : Pairwise fun i k => Disjoint (N i) (N k) := fun i k hik =>
    (hUd (hPmem i) (hPmem k) fun e => hik (hP (hji e))).mono (hNU i) (hNU k)
  have hoff : ∀ i t, ∀ y ∉ N i, θ i t y = y := by
    rintro (a | a)
    · exact hoff₁ a
    · exact hoff₂ a
  obtain ⟨ψ, hψ, hψoff, hψon⟩ := exists_isFixingIsotopy_combine N hNd θ
    (by rintro (a | a); exacts [hθ₁ a, hθ₂ a]) hoff
  -- a point moved into one of the sets comes from there
  have hback : ∀ i y, ψ 1 y ∈ N i → y ∈ N i := by
    intro i y hy
    by_cases h : ∃ k, y ∈ N k
    · obtain ⟨k, hk⟩ := h
      rcases eq_or_ne k i with rfl | hki
      · exact hk
      · have hm : θ k 1 y ∈ N k := mapsTo_of_forall_notMem_eq (θ k 1).injective (hoff k 1) hk
        rw [hψon k 1 y hk] at hy
        exact absurd hy (disjoint_left.1 (hNd hki) hm)
    · push Not at h
      rwa [hψoff 1 y h] at hy
  -- a crossing of the moved surface is the centre of one of the discs
  have hcentre₁ : ∀ a x, θ₁ a 1 (j x) ∈ fibreEnd → j x ∈ N₁ a → θ₁ a 1 (j x) ∈ G₁ a := by
    intro a x hy hx
    obtain ⟨x₀, hx₀, -⟩ := hdisc₁ a 0 (by simpa using hρ₁ a)
    have hc : ∀ y, θ₁ a 1 (j y) ∈ fibreEnd → j y ∈ N₁ a → y = a.1 := fun y hy hyN =>
      (hcr₁ a y (fibreValue_eq_zero.2 hy)).elim id fun e => by
        rw [e] at hy
        by_contra hne
        exact disjoint_left.1 (hUd ⟨y, Or.inl hy, rfl⟩ (hPmem (.inl a)) fun e => hne (hji e))
          (hU (j y)).1 hyN.1
    have hx₀' : x₀ = a.1 := by
      have h0 : fibreValue (θ₁ a 1 (j x₀)) = 0 := by
        rw [hx₀]
        exact fibreValue_eq_zero.2 (fibreEndChart_mem_fibreEnd.2 rfl)
      rcases hcr₁ a x₀ h0 with h | h
      · exact h
      · exact hji (h.symm.trans (hx₀.trans (hw₁ a).symm))
    rw [hc x hy hx, ← hx₀', hx₀]
    exact hdG₁ a 0 (by simpa using hρ₁ a)
  have hcentre₂ : ∀ a x, θ₂ a 1 (j x) ∈ sectionEnd → j x ∈ N₂ a → θ₂ a 1 (j x) ∈ G₂ a := by
    intro a x hy hx
    obtain ⟨x₀, hx₀, -⟩ := hdisc₂ a 0 (by simpa using hρ₂ a)
    have hc : ∀ y, θ₂ a 1 (j y) ∈ sectionEnd → j y ∈ N₂ a → y = a.1 := fun y hy hyN =>
      (hcr₂ a y (sectionValue_eq_zero.2 hy)).elim id fun e => by
        rw [e] at hy
        by_contra hne
        exact disjoint_left.1 (hUd ⟨y, Or.inr hy, rfl⟩ (hPmem (.inr a)) fun e => hne (hji e))
          (hU (j y)).1 hyN.1
    have hx₀' : x₀ = a.1 := by
      have h0 : sectionValue (θ₂ a 1 (j x₀)) = 0 := by
        rw [hx₀]
        exact sectionValue_eq_zero.2 (sectionEndChart_mem_sectionEnd.2 rfl)
      rcases hcr₂ a x₀ h0 with h | h
      · exact h
      · exact hji (h.symm.trans (hx₀.trans (hw₂ a).symm))
    rw [hc x hy hx, ← hx₀', hx₀]
    exact hdG₂ a 0 (by simpa using hρ₂ a)
  set G : Set (S2 × S2) := (⋃ a, G₁ a) ∪ ⋃ a, G₂ a
  have hcross : ∀ x, ψ 1 (j x) ∈ fibreEnd ∪ sectionEnd → ψ 1 (j x) ∈ G := by
    intro x hy
    by_cases h : ∃ i, j x ∈ N i
    · obtain ⟨a | a, ha⟩ := h
      · rw [hψon (.inl a) 1 _ ha] at hy ⊢
        have hm : θ₁ a 1 (j x) ∈ N₁ a :=
          mapsTo_of_forall_notMem_eq (θ₁ a 1).injective (hoff₁ a 1) ha
        exact Or.inl (mem_iUnion.2 ⟨a, hcentre₁ a x
          (hy.resolve_right fun h => hm.2 (Or.inr h)) ha⟩)
      · rw [hψon (.inr a) 1 _ ha] at hy ⊢
        have hm : θ₂ a 1 (j x) ∈ N₂ a :=
          mapsTo_of_forall_notMem_eq (θ₂ a 1).injective (hoff₂ a 1) ha
        exact Or.inr (mem_iUnion.2 ⟨a, hcentre₂ a x
          (hy.resolve_left fun h => hm.2 (Or.inr h)) ha⟩)
    · push Not at h
      rw [hψoff 1 _ h] at hy
      rcases hy with hy | hy
      · exact absurd (hN₁ ⟨x, hy⟩).2 (h (.inl ⟨x, hy⟩))
      · exact absurd (hN₂ ⟨x, hy⟩).2 (h (.inr ⟨x, hy⟩))
  have hKfix : ψ 1 '' K = K := by
    refine (image_congr fun y hy => hψoff 1 y ?_).trans (image_id' K)
    rintro (a | a) h <;> exact h.2 (Or.inl hy)
  -- the radius
  have hGo : IsOpen G := (isOpen_iUnion hGo₁).union (isOpen_iUnion hGo₂)
  have hKc : IsCompact (ψ 1 '' range j \ G ∪ K) :=
    (((isCompact_range hj.continuous).image (ψ 1).continuous).diff hGo).union hK
  have hsub : ψ 1 '' range j \ G ∪ K ⊆
      ⋃ n : ℕ, plainChart '' {z | ‖z.1‖ < n ∧ ‖z.2‖ < n} := by
    intro y hy
    obtain ⟨z, rfl⟩ : y ∈ range plainChart := by
      rw [range_plainChart]
      rcases hy with ⟨⟨_, ⟨x, rfl⟩, rfl⟩, hyG⟩ | hyK
      · exact fun h => hyG (hcross x h)
      · exact disjoint_left.1 hKC hyK
    obtain ⟨n, hn⟩ := exists_nat_gt (max ‖z.1‖ ‖z.2‖)
    exact mem_iUnion.2 ⟨n, z, max_lt_iff.1 hn, rfl⟩
  obtain ⟨n, hn⟩ := hKc.elim_directed_cover
    (fun n : ℕ => plainChart '' {z : ℂ × ℂ | ‖z.1‖ < n ∧ ‖z.2‖ < n})
    (fun n => isOpenMap_plainChart _ ((isOpen_lt
    continuous_fst.norm continuous_const).inter (isOpen_lt continuous_snd.norm continuous_const)))
    hsub (Monotone.directed_le fun a b hab => image_mono fun z hz =>
      ⟨hz.1.trans_le (Nat.cast_le.2 hab), hz.2.trans_le (Nat.cast_le.2 hab)⟩)
  obtain ⟨R, hnR, hR4, hRa, hRb⟩ : ∃ R : ℝ, (n : ℝ) ≤ R ∧ 4 < R ∧
      (∀ a, 4 * (‖w₁ a‖ + 1) < R ∧ R⁻¹ < ρ₁ a) ∧ ∀ a, 4 * (‖w₂ a‖ + 1) < R ∧ R⁻¹ < ρ₂ a :=
    ((eventually_ge_atTop (n : ℝ)).and ((eventually_gt_atTop 4).and
      ((eventually_all.2 fun a => (eventually_gt_atTop _).and
        (tendsto_inv_atTop_zero.eventually (eventually_lt_nhds (hρ₁ a)))).and
        (eventually_all.2 fun a => (eventually_gt_atTop _).and
          (tendsto_inv_atTop_zero.eventually (eventually_lt_nhds (hρ₂ a))))))).exists
  set e₁ := (Fintype.equivFin Z₁).symm
  set e₂ := (Fintype.equivFin Z₂).symm
  let D : EndData (Fintype.card Z₁) (Fintype.card Z₂) :=
    { radius := R
      fibre := w₁ ∘ e₁
      fibreVec := c₁ ∘ e₁
      fibreSign := ε₁ ∘ e₁
      antidiag := w₂ ∘ e₂
      antidiagVec := c₂ ∘ e₂
      antidiagSign := ε₂ ∘ e₂
      fibre_injective := fun a b h => e₁.injective (Subtype.ext (hji
        (by rw [hw₁, hw₁]; exact congrArg (fun w => fibreEndChart (0, w)) h)))
      antidiag_injective := fun a b h => e₂.injective (Subtype.ext (hji
        (by rw [hw₂, hw₂]; exact congrArg (fun w => sectionEndChartSwap (0, w)) h)))
      fibreVec_ne_zero := fun a => hc₁ _
      antidiagVec_ne_zero := fun a => hc₂ _
      fibreSign_eq := fun a => hε₁ _
      antidiagSign_eq := fun a => hε₂ _
      four_lt_radius := hR4
      fibre_lt := fun a => (hRa _).1
      antidiag_lt := fun a => (hRb _).1 }
  -- a disc of an isotopy of the family is one of the combined isotopy
  have hnear : ∀ i x, θ i 1 (j x) ∈ N i → j x ∈ N i ∧ ψ 1 (j x) = θ i 1 (j x) ∧
      ∀ v : TangentBundle I4 (S2 × S2), v.proj = j x →
        tangentMap I4 I4 (ψ 1) v = tangentMap I4 I4 (θ i 1) v := by
    intro i x hx
    have hxN : j x ∈ N i := by
      by_contra h
      rw [hoff i 1 _ h] at hx
      exact h hx
    refine ⟨hxN, hψon i 1 _ hxN, fun v hv => ?_⟩
    have hev : ⇑(ψ 1) =ᶠ[𝓝 v.proj] ⇑(θ i 1) := by
      have hopen : IsOpen (N i) := by rcases i with a | a; exacts [(hN₁ a).1, (hN₂ a).1]
      filter_upwards [hopen.mem_nhds (hv ▸ hxN : v.proj ∈ N i)] with y hy
      exact hψon i 1 y hy
    refine TotalSpace.ext hev.self_of_nhds (heq_of_eq ?_)
    exact DFunLike.congr_fun hev.mfderiv_eq v.2
  have hR0 : 0 < R := by linarith
  refine ⟨ψ, _, _, D, hψ, ?_, ?_, fun a z hz => ?_, fun a z hz => ?_⟩
  · rw [hKfix]
    intro y hy
    obtain ⟨z, hz, rfl⟩ := hn (Or.inr hy)
    exact ⟨z, ⟨hz.1.trans_le hnR, hz.2.trans_le hnR⟩, rfl⟩
  · refine Subset.antisymm ?_ ?_
    · rintro y ⟨hy, hyB⟩
      by_cases hyG : y ∈ G
      · obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := hy
        rcases hyG with hyG | hyG
        · obtain ⟨a, ha⟩ := mem_iUnion.1 hyG
          have hxN := hback (.inl a) _ (hGN₁ a ha)
          rw [hψon (.inl a) 1 _ hxN] at ha hyB ⊢
          obtain ⟨ξ, hξ, he⟩ := hG₁ a x ha
          refine Or.inl (mem_iUnion.2 ⟨e₁.symm a, (ξ, w₁ a),
            ⟨lt_of_not_ge fun h => hyB ?_, by simp [D]⟩, he.symm⟩)
          rw [show θ (.inl a) 1 (j x) = fibreEndChart (ξ, w₁ a) from he]
          refine fibreEndChart_mem_plainChart_image (hRa a).1 ?_ h
          nlinarith [hρw₁ a, norm_nonneg (w₁ a)]
        · obtain ⟨a, ha⟩ := mem_iUnion.1 hyG
          have hxN := hback (.inr a) _ (hGN₂ a ha)
          rw [hψon (.inr a) 1 _ hxN] at ha hyB ⊢
          obtain ⟨ξ, hξ, he⟩ := hG₂ a x ha
          refine Or.inr (mem_iUnion.2 ⟨e₂.symm a, (w₂ a, ξ),
            ⟨by simp [D], lt_of_not_ge fun h => hyB ?_⟩, he.symm⟩)
          rw [show θ (.inr a) 1 (j x) = sectionEndChart (w₂ a, ξ) from he]
          exact sectionEndChart_mem_plainChart_image (hRb a).1 h
      · obtain ⟨z, hz, rfl⟩ := hn (Or.inl ⟨hy, hyG⟩)
        exact absurd ⟨z, ⟨hz.1.le.trans hnR, hz.2.le.trans hnR⟩, rfl⟩ hyB
    · rintro y (hy | hy)
      · obtain ⟨a, ⟨ξ, w⟩, ⟨hξ, rfl⟩, rfl⟩ := mem_iUnion.1 hy
        obtain ⟨x, hx, -⟩ := hdisc₁ (e₁ a) ξ (hξ.trans (hRa (e₁ a)).2)
        obtain ⟨-, hψx, -⟩ := hnear (.inl (e₁ a)) x
          (hGN₁ _ (hx.symm ▸ hdG₁ _ ξ (hξ.trans (hRa (e₁ a)).2)))
        exact ⟨⟨j x, mem_range_self x, hψx.trans hx⟩,
          fibreEndChart_notMem_plainChart_image (hRa (e₁ a)).1 hξ⟩
      · obtain ⟨a, ⟨w, ξ⟩, ⟨rfl, hξ⟩, rfl⟩ := mem_iUnion.1 hy
        obtain ⟨x, hx, -⟩ := hdisc₂ (e₂ a) ξ (hξ.trans (hRb (e₂ a)).2)
        obtain ⟨-, hψx, -⟩ := hnear (.inr (e₂ a)) x
          (hGN₂ _ (hx.symm ▸ hdG₂ _ ξ (hξ.trans (hRb (e₂ a)).2)))
        exact ⟨⟨j x, mem_range_self x, hψx.trans hx⟩,
          sectionEndChart_notMem_plainChart_image hR0 hξ⟩
  · obtain ⟨ξ, w⟩ := z
    obtain ⟨hξ, rfl⟩ := hz
    obtain ⟨x, hx, hx', b, hb, hb0, hb1⟩ := hdisc₁ (e₁ a) ξ (hξ.trans (hRa (e₁ a)).2)
    obtain ⟨-, -, htm⟩ := hnear (.inl (e₁ a)) x
      (hGN₁ _ (hx.symm ▸ hdG₁ _ ξ (hξ.trans (hRa (e₁ a)).2)))
    exact ⟨x, (htm _ (hνp x)).trans hx', b, hb, (htm _ rfl).trans hb0, (htm _ rfl).trans hb1⟩
  · obtain ⟨w, ξ⟩ := z
    obtain ⟨rfl, hξ⟩ := hz
    obtain ⟨x, hx, hx', b, hb, hb0, hb1⟩ := hdisc₂ (e₂ a) ξ (hξ.trans (hRb (e₂ a)).2)
    obtain ⟨-, -, htm⟩ := hnear (.inr (e₂ a)) x
      (hGN₂ _ (hx.symm ▸ hdG₂ _ ξ (hξ.trans (hRb (e₂ a)).2)))
    rw [tangentMap_sectionEndChartSwap] at hx' hb0 hb1
    exact ⟨x, (htm _ (hνp x)).trans hx', b, hb, (htm _ rfl).trans hb0, (htm _ rfl).trans hb1⟩

universe v w

/-- **Every labelled filling of `S² × S²` has the class of one with a normal filling**, of the
same bidegree. -/
theorem exists_isNormalFilling_mk_eq {R : Type w} [CommRing R] {N : ℕ} {A : Theory.{v} R N}
    (F : LabelledFilling A productOrientation (OrientedFramedLink.empty I4 (S2 × S2))) :
    ∃ (k₁ k₂ : ℕ) (D : EndData k₁ k₂) (F' : LabelledFilling A productOrientation _),
      D.IsNormalFilling F'.filling ∧ F'.degree = F.degree ∧
        SkeinModule.mk F' = SkeinModule.mk F := by
  -- the centres and the balls moved off the spheres
  obtain ⟨w₀, hw₀⟩ := exists_motion_notMem fun i => (F.filling.ball i).centre
  let F₁ := F.isotopyPush (isFixingIsotopy_motion w₀)
  have hc : ∀ i, (F₁.filling.ball i).centre ∉ fibreEnd ∪ sectionEnd := fun i => by
    show motion ((1 : ℝ) • w₀) ((F.filling.ball i).centre) ∉ _
    rw [one_smul]
    exact hw₀ i
  obtain ⟨ψ₀, hψ₀, -, hball⟩ := exists_isFixingIsotopy_balls_disjoint F₁.filling.ball
    F₁.filling.disjoint' isClosed_ends hc isOpen_univ fun _ => subset_univ _
  let F₂ := F₁.isotopyPush hψ₀
  have himg : ∀ i, IsCompact (F₂.filling.ball i).image := fun i => by
    obtain ⟨U, -, hU1, hsm, -⟩ := (F₂.filling.ball i).exists_open'
    exact (isCompact_closedBall _ _).image_of_continuousOn (hsm.continuousOn.mono hU1)
  set K := ⋃ i, (F₂.filling.ball i).image
  have hKC : Disjoint K (fibreEnd ∪ sectionEnd) := by
    refine disjoint_iUnion_left.2 fun i => ?_
    have h := hball i
    rw [← Ball.image_push (ψ₀ 1) (hψ₀.preserves productOrientation 1)] at h
    exact h
  -- the surface made transverse
  obtain ⟨S, _, _, _, _, _, oS, ι, ν, hι, hιi, hιd, hν, hνp, hνt, hcar, hbd, hfr, hnm⟩ :=
    F₂.filling.surface.exists_parametrization'
  have hιK : MapsTo ι ((𝓡∂ 2).boundary S) K := fun s hs => by
    have h : ι s ∈ F₂.filling.surface.boundary := hbd ▸ mem_image_of_mem ι hs
    rw [F₂.filling.boundary_eq'] at h
    rcases h with h | h
    · simp [OrientedFramedLink.empty, OrientedFramedLink.carrier] at h
    · obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨i, p, sphere_subset_closedBall p.2, hp⟩
  obtain ⟨w, hwK, hfin, hint, hfib, hsec⟩ :=
    exists_motion_transverse hι (isCompact_iUnion himg) hιK hKC
  let F₃ := F₂.isotopyPush (isFixingIsotopy_motion w)
  set m := motion w
  have hm : (motion ((1 : ℝ) • w)) = m := by rw [one_smul]
  have hmt : Injective (tangentMap I4 I4 m) := LeftInverse.injective (tangentMap_symm_tangentMap m)
  have hcomp : ∀ s (a : TangentSpace (𝓡∂ 2) s),
      (⟨m (ι s), mfderiv (𝓡∂ 2) I4 (m ∘ ι) s a⟩ : TangentBundle I4 (S2 × S2)) =
        tangentMap I4 I4 m ⟨ι s, mfderiv (𝓡∂ 2) I4 ι s a⟩ := fun s a =>
    tangentMap_comp_at (⟨s, a⟩ : TangentBundle (𝓡∂ 2) S) (m.mdifferentiable (by simp) _)
      ((hι s).mdifferentiableAt (by simp))
  -- straightened
  obtain ⟨ψ, k₁, k₂, D, hψ, hballs, hdiff, hfibre, hanti⟩ :=
    exists_isFixingIsotopy_normal oS (j := m ∘ ι) (m.contMDiff.comp hι) (m.injective.comp hιi)
      ((m.contMDiff.contMDiff_tangentMap (by simp)).comp hν) (fun s => congrArg m (hνp s))
      (fun s a h => hνt s a (hmt (h.trans (hcomp s a))))
      ((isCompact_iUnion himg).image m.continuous)
      (disjoint_left.2 fun y ⟨p, hp, hpy⟩ hy => hwK p hp (hpy ▸ hy)) hfin hint hfib hsec
  let F₄ := F₃.isotopyPush hψ
  have hcarrier : F₄.filling.surface.carrier = ψ 1 '' range (m ∘ ι) := by
    show ψ 1 '' (motion ((1 : ℝ) • w) '' F₂.filling.surface.carrier) = _
    rw [hm, hcar, range_comp m ι]
  have hframes : ∀ x (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) x)),
      b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) x)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oS.toFun x) →
      (tangentMap I4 I4 (ψ 1) ⟨(m ∘ ι) x, mfderiv (𝓡∂ 2) I4 (m ∘ ι) x (b 0)⟩,
        tangentMap I4 I4 (ψ 1) ⟨(m ∘ ι) x, mfderiv (𝓡∂ 2) I4 (m ∘ ι) x (b 1)⟩) ∈
          F₄.filling.surface.frames := by
    intro x b hb
    show _ ∈ Prod.map _ _ '' (Prod.map (tangentMap I4 I4 (motion ((1 : ℝ) • w)))
      (tangentMap I4 I4 (motion ((1 : ℝ) • w))) '' F₂.filling.surface.frames)
    rw [hm, hfr]
    exact ⟨_, ⟨_, ⟨x, b, hb, rfl⟩, rfl⟩, Prod.ext
      (congrArg (tangentMap I4 I4 (ψ 1)) (hcomp x (b 0)).symm)
      (congrArg (tangentMap I4 I4 (ψ 1)) (hcomp x (b 1)).symm)⟩
  have hnormal : ∀ x, tangentMap I4 I4 (ψ 1) (tangentMap I4 I4 m (ν x)) ∈
      F₄.filling.surface.normal := fun x => by
    show _ ∈ tangentMap I4 I4 (ψ 1) ''
      (tangentMap I4 I4 (motion ((1 : ℝ) • w)) '' F₂.filling.surface.normal)
    rw [hm, hnm]
    exact mem_image_of_mem _ (mem_image_of_mem _ (mem_range_self x))
  refine ⟨k₁, k₂, D, F₄, ⟨fun i => ?_, by rw [hcarrier]; exact hdiff, fun a z hz => ?_,
    fun a z hz => ?_, fun a z hz => ?_, fun a z hz => ?_⟩, ?_, ?_⟩
  · have e : (F₄.filling.ball i).image =
        ψ 1 '' (motion ((1 : ℝ) • w) '' (F₂.filling.ball i).image) :=
      (Ball.image_push (ψ 1) (hψ.preserves productOrientation 1) _).trans (congrArg _
        (Ball.image_push _ ((isFixingIsotopy_motion w).preserves productOrientation 1) _))
    rw [e, hm]
    exact (image_mono (image_mono (subset_iUnion (fun i => (F₂.filling.ball i).image) i))).trans
      hballs
  · obtain ⟨x, -, b, hb, h0, h1⟩ := hfibre a z hz
    exact h0 ▸ h1 ▸ hframes x b hb
  · obtain ⟨x, hx, -⟩ := hfibre a z hz
    exact hx ▸ hnormal x
  · obtain ⟨x, -, b, hb, h0, h1⟩ := hanti a z hz
    exact h0 ▸ h1 ▸ hframes x b hb
  · obtain ⟨x, hx, -⟩ := hanti a z hz
    exact hx ▸ hnormal x
  · simp only [F₄, F₃, F₂, F₁, LabelledFilling.degree_isotopyPush]
  · simp only [F₄, F₃, F₂, F₁, SkeinModule.mk_isotopyPush]

end Lasagna.SphereSquare

end
