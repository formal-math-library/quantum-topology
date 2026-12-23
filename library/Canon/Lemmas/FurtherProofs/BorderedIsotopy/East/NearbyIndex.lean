/-
Which sheet of the limit a section of late twisted curves follows.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Source.SheetMatching

/-!
# The index of a section of late twisted curves

Over a half disc at the edge, at heights tending to its own, let the values of a twisted curve on
its sheets be different off the centre.  A section of late curves that exists, late, over every
compact part without the centre then follows one of these sheets, which may change with the index;
sections that differ follow different sheets; and a section that exists at the centre too converges
there to the value of its sheet.

## Main results

* `BorderedFloer.Isotopy.IsApproximationOn.eventually_mem_of_fibre`: values of late fibres.
* `BorderedFloer.Isotopy.IsApproximationOn.exists_sheet_index`: the index.
* `BorderedFloer.Isotopy.IsApproximationOn.tendsto_at_centre`: the centre.
* `BorderedFloer.Isotopy.IsApproximationOn.eventually_index_ne`: different sections.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy.IsApproximationOn

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedSequence Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {Jn : ℕ → H.StructureFamily} {x y x' y' : H.Generator} {O : Set ℂ}
  {ρs ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)]
  {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
  {t R : ℝ} {δ : ℕ → ℝ} {S : Fin H.genus → ℂ → X}
  (hA : IsApproximationOn H O J Jn x y ρs x' y' ρs' Pm Pp E u v w Pmn Ppn En un vn)
  (hR1 : R ≤ 1) (hδ : Tendsto δ atTop (𝓝 0))
  (hO : ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im},
    StripCover.toDisc (East.eastPoint t ζ) ∈ O)
  (hSall : ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, ∀ q, q ∉ Pm ∪ Pp →
    v q = East.eastPoint t ζ → ∃ i, S i ζ = q)

include hA hR1 hδ hO hSall

/-- **The values of late fibres** are, near a point of the half disc, in every open set that holds
the values of the sheets there. -/
theorem eventually_mem_of_fibre {U : Set H.Surface} (hU : IsOpen U) {ζ : ℂ}
    (hζ : ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}) (hmem : ∀ i, u (S i ζ) ∈ U) :
    ∀ᶠ a : ℕ × ℂ in atTop ×ˢ 𝓝[ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}] ζ,
      ∀ q, q ∉ Pmn a.1 ∪ Ppn a.1 → vn a.1 q = East.eastPoint (t + δ a.1) a.2 →
        un a.1 q ∈ U := by
  have := hA.borderedRiemannSurface
  have := hA.compactSpace
  set Dsc : Set ℂ := ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}
  have hre : ∀ (s : ℝ), ∀ ζ' ∈ Dsc, (East.eastPoint s ζ').re ∈ Icc (0 : ℝ) 1 := fun s ζ' hζ' =>
    East.eastPoint_mem_strip s ((mem_ball_zero_iff.1 hζ'.1).le.trans hR1) hζ'.2
  have hall : ∀ b ∈ SymmetricProductSpace.points
      (fibreValues H.1.1 w (StripCover.toDisc (East.eastPoint t ζ))), b ∈ U := fun b hb => by
    obtain ⟨q, hq, rfl⟩ := (hA.curve.mem_fibreValues_iff hA.tautological
      (StripCover.norm_toDisc_le (hre t ζ hζ)) b).1 hb
    obtain ⟨hqP, hqv⟩ := (hA.isStripMap.completion_fibre (hre t ζ hζ)).subset hq
    obtain ⟨i, rfl⟩ := hSall ζ hζ q hqP hqv
    exact hmem i
  obtain ⟨wn, hwn, hlim⟩ := hA.converges
  have hpt : Tendsto (fun a : ℕ × ℂ => East.eastPoint (t + δ a.1) a.2)
      (atTop ×ˢ 𝓝[Dsc] ζ) (𝓝 (East.eastPoint t ζ)) := by
    have h1 : Tendsto (fun a : ℕ × ℂ => t + δ a.1) (atTop ×ˢ 𝓝[Dsc] ζ) (𝓝 t) := by
      simpa using (hδ.comp tendsto_fst).const_add t
    have h2 : Tendsto (fun a : ℕ × ℂ => a.2) (atTop ×ˢ 𝓝[Dsc] ζ) (𝓝 ζ) :=
      tendsto_snd.mono_right nhdsWithin_le_nhds
    simp only [East.eastPoint]
    exact ((((Complex.continuous_ofReal.tendsto t).comp h1).mul_const Complex.I).const_add
      1).add (h2.const_mul Complex.I)
  have htd : Tendsto (fun a : ℕ × ℂ => StripCover.toDisc (East.eastPoint (t + δ a.1) a.2))
      (atTop ×ˢ 𝓝[Dsc] ζ) (𝓝 (StripCover.toDisc (East.eastPoint t ζ))) := by
    have h1 : ContinuousAt StripCover.toDisc (East.eastPoint t ζ) :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (StripCover.exp_add_I_ne_zero (hre t ζ hζ))
    exact h1.tendsto.comp hpt
  have hD : ∀ᶠ a : ℕ × ℂ in atTop ×ˢ 𝓝[Dsc] ζ, a.2 ∈ Dsc :=
    tendsto_snd.eventually (eventually_mem_nhdsWithin (a := ζ))
  have hev := ((hlim _ (hO ζ hζ)).comp (tendsto_fst.prodMk (tendsto_nhdsWithin_iff.2
    ⟨htd, hD.mono fun a ha => mem_closedBall_zero_iff.2
      (StripCover.norm_toDisc_le (hre _ _ ha))⟩))).eventually
        ((SymmetricProductSpace.isOpen_setOf_forall_mem hU).mem_nhds hall)
  filter_upwards [hev, hD] with a ha haD q hqP hqv
  exact ha _ (((hA.curves a.1).mem_fibreValues_iff (hwn a.1)
    (StripCover.norm_toDisc_le (hre _ _ haD)) _).2
    ⟨q, (StripCover.IsStripMap.completion_of_notMem hqP).trans (congrArg _ hqv), rfl⟩)

variable (hR : 0 < R) (hS : ∀ i, East.IsSheet Pm Pp v t R (S i))
  (hdist : ∀ ζ ∈ (ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}) \ {0},
    Function.Injective fun i => u (S i ζ))

include hR hS hdist

/-- **The index of a section.** -/
theorem exists_sheet_index {γ : ∀ n, ℂ → Xn n}
    (hγ : ∀ L : Set ℂ, IsCompact L → L ⊆ (ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}) \ {0} →
      ∀ᶠ n in atTop, ContinuousOn (γ n) L ∧ ∀ ζ ∈ L,
        γ n ζ ∉ Pmn n ∪ Ppn n ∧ vn n (γ n ζ) = East.eastPoint (t + δ n) ζ) :
    ∃ idx : ℕ → Fin H.genus, ∀ i, ∀ ζ ∈ (ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}) \ {0},
      Tendsto (fun a : ℕ × ℂ => un a.1 (γ a.1 a.2))
        ((atTop ⊓ 𝓟 {n | idx n = i}) ×ˢ 𝓝[ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}] ζ)
        (𝓝 (u (S i ζ))) := by
  classical
  have := hA.borderedRiemannSurface
  have := hA.compactSpace
  have := fun n => (hA.curves n).source.1
  have := fun n => (hA.curves n).source.2
  set Dsc : Set ℂ := ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}
  have hclosed : IsClosed {ζ : ℂ | 0 ≤ ζ.im} := isClosed_le continuous_const Complex.continuous_im
  -- open sets separating the values near a point
  have hloc : ∀ ζ ∈ Dsc \ {0}, ∃ (d : ℝ) (N : Fin H.genus → Set H.Surface), 0 < d ∧
      closedBall ζ d ∩ {ζ : ℂ | 0 ≤ ζ.im} ⊆ Dsc \ {0} ∧ (∀ i, IsOpen (N i)) ∧
      Pairwise (fun i l => Disjoint (N i) (N l)) ∧
      (∀ ζ' ∈ ball ζ d ∩ Dsc, ∀ i, u (S i ζ') ∈ N i) ∧
      ∀ᶠ n in atTop, ∀ ζ' ∈ ball ζ d ∩ Dsc, ∀ q, q ∉ Pmn n ∪ Ppn n →
        vn n q = East.eastPoint (t + δ n) ζ' → ∃ i, un n q ∈ N i := by
    intro ζ hζ
    obtain ⟨U, hU, hUd⟩ := (finite_range fun i => u (S i ζ)).t2_separation
    set N : Fin H.genus → Set H.Surface := fun i => U (u (S i ζ))
    have hev := eventually_mem_of_fibre hA hR1 hδ hO hSall (isOpen_iUnion fun i => (hU _).2)
      hζ.1 (U := ⋃ i, N i) fun i => mem_iUnion.2 ⟨i, (hU _).1⟩
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 hev
    have hval : ∀ᶠ ζ' in 𝓝[Dsc] ζ, pb ζ' ∧ ∀ i, u (S i ζ') ∈ N i := hpb.and <|
      eventually_all.2 fun i => ((hA.curve.continuous.1.comp_continuousOn (hS i).continuousOn) ζ
        hζ.1).eventually_mem ((hU _).2.mem_nhds (hU _).1)
    obtain ⟨d₁, hd₁, hd₁sub⟩ := Metric.mem_nhdsWithin_iff.1 hval
    have h0 : 0 < ‖ζ‖ := norm_pos_iff.2 hζ.2
    have h1 : 0 < R - ‖ζ‖ := sub_pos.2 (mem_ball_zero_iff.1 hζ.1.1)
    obtain ⟨d, hd, hdd₁, hd0, hdR⟩ : ∃ d > 0, d ≤ d₁ ∧ d < ‖ζ‖ ∧ d < R - ‖ζ‖ :=
      ⟨min d₁ (min ‖ζ‖ (R - ‖ζ‖) / 2), lt_min hd₁ (half_pos (lt_min h0 h1)), min_le_left _ _,
        (min_le_right _ _).trans_lt
          ((half_lt_self (lt_min h0 h1)).trans_le (min_le_left _ _)),
        (min_le_right _ _).trans_lt
          ((half_lt_self (lt_min h0 h1)).trans_le (min_le_right _ _))⟩
    refine ⟨d, N, hd, fun z hz => ?_, fun i => (hU _).2, fun i l hil =>
      hUd (mem_range_self i) (mem_range_self l) fun e => hil (hdist ζ hζ e), fun ζ' hζ' =>
        (hd₁sub ⟨ball_subset_ball hdd₁ hζ'.1, hζ'.2⟩).2,
      hpa.mono fun n hn ζ' hζ' q hq hv => mem_iUnion.1
        (hab hn (hd₁sub ⟨ball_subset_ball hdd₁ hζ'.1, hζ'.2⟩).1 q hq hv)⟩
    have hzd : ‖z - ζ‖ ≤ d := mem_closedBall_iff_norm.1 hz.1
    refine ⟨⟨mem_ball_zero_iff.2 ?_, hz.2⟩, fun h => ?_⟩
    · linarith [norm_le_norm_add_norm_sub' z ζ]
    · rw [mem_singleton_iff.1 h, zero_sub, norm_neg] at hzd
      linarith
  -- near a point a section stays by its sheet
  have hspread : ∀ (ζ : ℂ) (d : ℝ) (N : Fin H.genus → Set H.Surface),
      closedBall ζ d ∩ {ζ : ℂ | 0 ≤ ζ.im} ⊆ Dsc \ {0} → (∀ i, IsOpen (N i)) →
      Pairwise (fun i l => Disjoint (N i) (N l)) →
      (∀ ζ' ∈ ball ζ d ∩ Dsc, ∀ i, u (S i ζ') ∈ N i) →
      (∀ᶠ n in atTop, ∀ ζ' ∈ ball ζ d ∩ Dsc, ∀ q, q ∉ Pmn n ∪ Ppn n →
        vn n q = East.eastPoint (t + δ n) ζ' → ∃ i, un n q ∈ N i) →
      ∀ (F : Filter ℕ), F ≤ atTop → ∀ i, ∀ ζ₁ ∈ ball ζ d ∩ Dsc,
        (∀ᶠ n in F, un n (γ n ζ₁) ∈ N i) → ∀ ζ₂ ∈ ball ζ d ∩ Dsc,
          Tendsto (fun a : ℕ × ℂ => un a.1 (γ a.1 a.2)) (F ×ˢ 𝓝[Dsc] ζ₂) (𝓝 (u (S i ζ₂))) := by
    intro ζ d N hsub hNo hNd hval hev F hF i ζ₁ hζ₁ h₁ ζ₂ hζ₂
    have hLK : IsCompact (closedBall ζ d ∩ {ζ : ℂ | 0 ≤ ζ.im}) :=
      (isCompact_closedBall _ _).inter_right hclosed
    have hBL : ball ζ d ∩ Dsc ⊆ closedBall ζ d ∩ {ζ : ℂ | 0 ≤ ζ.im} := fun z hz =>
      ⟨ball_subset_closedBall hz.1, hz.2.2⟩
    have hpre : IsPreconnected (ball ζ d ∩ Dsc) :=
      ((convex_ball ζ d).inter ((convex_ball _ _).inter (convex_halfSpace_im_ge 0))).isPreconnected
    have hmain : ∀ᶠ n in F, ∀ ζ' ∈ ball ζ d ∩ Dsc, γ n ζ' ∉ Pmn n ∪ Ppn n ∧
        vn n (γ n ζ') = East.eastPoint (t + δ n) ζ' ∧ un n (γ n ζ') ∈ N i := by
      filter_upwards [hF (hev.and (hγ _ hLK hsub)), h₁] with n ⟨hn, hc, hl⟩ h1
      have hsub' : (fun z => un n (γ n z)) '' (ball ζ d ∩ Dsc) ⊆
          N i ∪ ⋃ l ∈ ({i}ᶜ : Set (Fin H.genus)), N l := by
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨l, hl'⟩ := hn z hz _ (hl z (hBL hz)).1 (hl z (hBL hz)).2
        rcases eq_or_ne l i with rfl | hne
        · exact .inl hl'
        · exact .inr (mem_biUnion hne hl')
      have := (hpre.image _ ((hA.curves n).continuous.1.comp_continuousOn
        (hc.mono hBL))).subset_left_of_subset_union (hNo i)
        (isOpen_biUnion fun l _ => hNo l) (disjoint_iUnion₂_right.2 fun l hl => hNd (Ne.symm hl))
        hsub' ⟨_, mem_image_of_mem _ hζ₁, h1⟩
      exact fun ζ' hζ' => ⟨(hl _ (hBL hζ')).1, (hl _ (hBL hζ')).2, this (mem_image_of_mem _ hζ')⟩
    refine tendsto_nhds.2 fun M hMo hM => ?_
    have hU := eventually_mem_of_fibre hA hR1 hδ hO hSall
      (U := (M ∩ N i) ∪ ⋃ l ∈ ({i}ᶜ : Set (Fin H.genus)), N l)
      ((hMo.inter (hNo i)).union (isOpen_biUnion fun l _ => hNo l)) hζ₂.2 fun l => by
        rcases eq_or_ne l i with rfl | hne
        · exact .inl ⟨hM, hval ζ₂ hζ₂ l⟩
        · exact .inr (mem_biUnion hne (hval ζ₂ hζ₂ l))
    filter_upwards [hU.filter_mono (prod_mono_left _ hF), tendsto_fst.eventually hmain,
      tendsto_snd.eventually (eventually_mem_nhdsWithin (a := ζ₂)),
      tendsto_snd.eventually (nhdsWithin_le_nhds (isOpen_ball.mem_nhds hζ₂.1))]
      with a ha hm haD had
    obtain ⟨hP, hv, hN⟩ := hm a.2 ⟨had, haD⟩
    rcases ha _ hP hv with h | h
    · exact h.1
    · obtain ⟨l, hl, hmem⟩ := mem_iUnion₂.1 h
      exact absurd hmem (disjoint_left.1 (hNd (Ne.symm hl)) hN)
  -- the index, read at one point
  set ζ₀ : ℂ := (R / 2 : ℝ) * Complex.I
  have hζ₀ : ζ₀ ∈ Dsc \ {0} :=
    ⟨⟨by simp [ζ₀, abs_of_pos hR, hR], show (0 : ℝ) ≤ ζ₀.im by simp [ζ₀]; linarith⟩,
      by simp [ζ₀, hR.ne']⟩
  obtain ⟨d₀, N₀, hd₀, hsub₀, hN₀o, hN₀d, hval₀, hev₀⟩ := hloc ζ₀ hζ₀
  have hin₀ : ∀ᶠ n in atTop, ∃ i, un n (γ n ζ₀) ∈ N₀ i := by
    filter_upwards [hev₀, hγ {ζ₀} isCompact_singleton (singleton_subset_iff.2 hζ₀)]
      with n hn ⟨_, hl⟩
    exact hn ζ₀ ⟨mem_ball_self hd₀, hζ₀.1⟩ _ (hl ζ₀ rfl).1 (hl ζ₀ rfl).2
  have : Nonempty (Fin H.genus) := ⟨hin₀.exists.choose_spec.choose⟩
  set idx : ℕ → Fin H.genus := fun n => Classical.epsilon fun i => un n (γ n ζ₀) ∈ N₀ i
  refine ⟨idx, fun i => ?_⟩
  set F : Filter ℕ := atTop ⊓ 𝓟 {n | idx n = i}
  set G : Set ℂ := {ζ | Tendsto (fun a : ℕ × ℂ => un a.1 (γ a.1 a.2)) (F ×ˢ 𝓝[Dsc] ζ)
    (𝓝 (u (S i ζ)))}
  have h₀ : ζ₀ ∈ G := hspread ζ₀ d₀ N₀ hsub₀ hN₀o hN₀d hval₀ hev₀ F inf_le_left i ζ₀
    ⟨mem_ball_self hd₀, hζ₀.1⟩ (by
      filter_upwards [inf_le_left (b := 𝓟 {n | idx n = i}) hin₀,
        inf_le_right (a := (atTop : Filter ℕ)) (mem_principal_self _)] with n hn hi
      exact hi ▸ Classical.epsilon_spec hn) ζ₀ ⟨mem_ball_self hd₀, hζ₀.1⟩
  have hdich : ∀ ζ ∈ Dsc \ {0}, ∃ W : Set ℂ, IsOpen W ∧ ζ ∈ W ∧
      (W ∩ (Dsc \ {0}) ⊆ G ∨ Disjoint (W ∩ (Dsc \ {0})) G) := by
    intro ζ hζ
    obtain ⟨d, N, hd, hsub, hNo, hNd, hval, hev⟩ := hloc ζ hζ
    refine ⟨ball ζ d, isOpen_ball, mem_ball_self hd, ?_⟩
    by_cases hmeet : ∃ ζ₁ ∈ ball ζ d ∩ (Dsc \ {0}), ζ₁ ∈ G
    · obtain ⟨ζ₁, hζ₁, hG⟩ := hmeet
      obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1
        (hG.eventually ((hNo i).mem_nhds (hval ζ₁ ⟨hζ₁.1, hζ₁.2.1⟩ i)))
      exact .inl fun ζ₂ hζ₂ => hspread ζ d N hsub hNo hNd hval hev F inf_le_left i ζ₁
        ⟨hζ₁.1, hζ₁.2.1⟩ (hpa.mono fun n hn => hab hn (hpb.self_of_nhdsWithin hζ₁.2.1)) ζ₂
        ⟨hζ₂.1, hζ₂.2.1⟩
    · exact .inr (disjoint_left.2 fun z h h' => hmeet ⟨z, h, h'⟩)
  intro ζ hζ
  by_contra hnot
  set A := ⋃₀ {W : Set ℂ | IsOpen W ∧ W ∩ (Dsc \ {0}) ⊆ G}
  set B := ⋃₀ {W : Set ℂ | IsOpen W ∧ Disjoint (W ∩ (Dsc \ {0})) G}
  have hcov : Dsc \ {0} ⊆ A ∪ B := fun z hz => by
    obtain ⟨W, hWo, hW, h | h⟩ := hdich z hz
    · exact .inl ⟨W, ⟨hWo, h⟩, hW⟩
    · exact .inr ⟨W, ⟨hWo, h⟩, hW⟩
  have hA0 : ((Dsc \ {0}) ∩ A).Nonempty := by
    rcases hcov hζ₀ with h | ⟨W, ⟨-, hW⟩, hζW⟩
    · exact ⟨ζ₀, hζ₀, h⟩
    · exact absurd h₀ (disjoint_left.1 hW ⟨hζW, hζ₀⟩)
  have hB0 : ((Dsc \ {0}) ∩ B).Nonempty := by
    rcases hcov hζ with ⟨W, ⟨-, hW⟩, hζW⟩ | h
    · exact absurd (hW ⟨hζW, hζ⟩) hnot
    · exact ⟨ζ, hζ, h⟩
  obtain ⟨z, hz, ⟨W, ⟨-, hW⟩, hzW⟩, W', ⟨-, hW'⟩, hzW'⟩ :=
    isPreconnected_halfDisc_diff R A B (isOpen_sUnion fun W hW => hW.1)
      (isOpen_sUnion fun W hW => hW.1) hcov hA0 hB0
  exact disjoint_left.1 hW' ⟨hzW', hz⟩ (hW ⟨hzW, hz⟩)

omit hdist in
/-- **The centre.**  A section that converges off the centre to a sheet and exists at the centre
converges there, too. -/
theorem tendsto_at_centre {F : Filter ℕ} (hF : F ≤ atTop) {γ : ∀ n, ℂ → Xn n}
    (hγ : ∀ᶠ n in F, ContinuousOn (γ n) (ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}) ∧
      ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im},
        γ n ζ ∉ Pmn n ∪ Ppn n ∧ vn n (γ n ζ) = East.eastPoint (t + δ n) ζ) {i : Fin H.genus}
    (hlim : ∀ ζ ∈ (ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}) \ {0},
      Tendsto (fun a : ℕ × ℂ => un a.1 (γ a.1 a.2))
        (F ×ˢ 𝓝[ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}] ζ) (𝓝 (u (S i ζ)))) :
    Tendsto (fun a : ℕ × ℂ => un a.1 (γ a.1 a.2))
      (F ×ˢ 𝓝[ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}] 0) (𝓝 (u (S i 0))) := by
  classical
  have := hA.borderedRiemannSurface
  have := hA.compactSpace
  set Dsc : Set ℂ := ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}
  have h0D : (0 : ℂ) ∈ Dsc := ⟨mem_ball_self hR, show (0 : ℝ) ≤ (0 : ℂ).im by simp⟩
  refine tendsto_nhds.2 fun M hMo hM => ?_
  obtain ⟨U, hU, hUd⟩ := (finite_range fun l => u (S l 0)).t2_separation
  set a₀ := u (S i 0)
  set W := ⋃ l ∈ {l | u (S l 0) ≠ a₀}, U (u (S l 0))
  have hWo : IsOpen W := isOpen_biUnion fun l _ => (hU _).2
  have hMU : IsOpen (M ∩ U a₀) := hMo.inter (hU _).2
  have hdisj : Disjoint (M ∩ U a₀) W := disjoint_iUnion₂_right.2 fun l hl =>
    (hUd (mem_range_self i) (mem_range_self l) (Ne.symm hl)).mono_left inter_subset_right
  have hev := eventually_mem_of_fibre hA hR1 hδ hO hSall (hMU.union hWo) h0D fun l => by
    by_cases hl : u (S l 0) = a₀
    · exact .inl (by rw [hl]; exact ⟨hM, (hU _).1⟩)
    · exact .inr (mem_biUnion hl (hU _).1)
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 hev
  have hin : ∀ᶠ z in 𝓝[Dsc] 0, pb z ∧ u (S i z) ∈ M ∩ U a₀ := hpb.and
    (((hA.curve.continuous.1.comp_continuousOn (hS i).continuousOn) 0 h0D).eventually_mem
      (hMU.mem_nhds ⟨hM, (hU _).1⟩))
  obtain ⟨d₀, hd₀, hdsub⟩ := Metric.mem_nhdsWithin_iff.1 hin
  obtain ⟨d, hd, hdd₀, hdR⟩ : ∃ d > 0, d ≤ d₀ ∧ d ≤ R :=
    ⟨min d₀ R, lt_min hd₀ hR, min_le_left _ _, min_le_right _ _⟩
  set ζ₁ : ℂ := (d / 2 : ℝ) * Complex.I
  have hζ₁d : ζ₁ ∈ ball (0 : ℂ) d := by simp [ζ₁, abs_of_pos hd, hd]
  have hζ₁ : ζ₁ ∈ Dsc \ {0} :=
    ⟨⟨ball_subset_ball hdR hζ₁d, show (0 : ℝ) ≤ ζ₁.im by simp [ζ₁]; linarith⟩,
      by simp [ζ₁, hd.ne']⟩
  have hB : IsPreconnected (ball (0 : ℂ) d ∩ Dsc) :=
    ((convex_ball 0 d).inter ((convex_ball _ _).inter (convex_halfSpace_im_ge 0))).isPreconnected
  obtain ⟨qa, hqa, qb, hqb, hqab⟩ := eventually_prod_iff.1 ((hlim ζ₁ hζ₁).eventually
    (hMU.mem_nhds (hdsub ⟨ball_subset_ball hdd₀ hζ₁d, hζ₁.1⟩).2))
  have hmain : ∀ᶠ n in F, ∀ z ∈ ball (0 : ℂ) d ∩ Dsc, un n (γ n z) ∈ M ∩ U a₀ := by
    filter_upwards [hF hpa, hγ, hqa] with n hn ⟨hc, hl⟩ h1 z hz
    have hsub : (fun z => un n (γ n z)) '' (ball (0 : ℂ) d ∩ Dsc) ⊆ (M ∩ U a₀) ∪ W := by
      rintro _ ⟨z', hz', rfl⟩
      exact hab hn (hdsub ⟨ball_subset_ball hdd₀ hz'.1, hz'.2⟩).1 _ (hl z' hz'.2).1 (hl z' hz'.2).2
    exact (hB.image _ ((hA.curves n).continuous.1.comp_continuousOn (hc.mono inter_subset_right))
      ).subset_left_of_subset_union hMU hWo hdisj hsub
      ⟨_, mem_image_of_mem _ ⟨hζ₁d, hζ₁.1⟩, hqab h1 (hqb.self_of_nhdsWithin hζ₁.1)⟩
      (mem_image_of_mem _ hz)
  filter_upwards [tendsto_fst.eventually hmain,
    tendsto_snd.eventually (eventually_mem_nhdsWithin (a := (0 : ℂ))),
    tendsto_snd.eventually (nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hd))] with a ha haD had
  exact (ha a.2 ⟨had, haD⟩).1

omit hdist hSall hδ hR in
/-- **Different sections follow different sheets.** -/
theorem eventually_index_ne {ι κ : Type*} [Fintype ι] [Fintype κ] (D : DeformationData v ι κ)
    {b : ℕ → D.Parameter} (hb : Tendsto b atTop (𝓝 0)) {γ γ' : ∀ n, ℂ → Xn n}
    {idx idx' : ℕ → Fin H.genus} {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im})
    (hdef : ∀ i, ∀ᶠ n in atTop, D.deform (b n) (S i ζ) = East.eastPoint (t + δ n) ζ)
    (hsimple : ∀ i, DiscBranchedCover.IsSimplePoint (StripCover.completion v Pm Pp) (S i ζ))
    (hsep : ∀ i, ∀ q, StripCover.completion v Pm Pp q = StripCover.completion v Pm Pp (S i ζ) →
      u q = u (S i ζ) → q = S i ζ)
    (hlifts : ∀ᶠ n in atTop,
      (γ n ζ ∉ Pmn n ∪ Ppn n ∧ vn n (γ n ζ) = East.eastPoint (t + δ n) ζ) ∧
      (γ' n ζ ∉ Pmn n ∪ Ppn n ∧ vn n (γ' n ζ) = East.eastPoint (t + δ n) ζ) ∧
      γ n ζ ≠ γ' n ζ)
    (hlim : ∀ i, Tendsto (fun n => un n (γ n ζ)) (atTop ⊓ 𝓟 {n | idx n = i}) (𝓝 (u (S i ζ))))
    (hlim' : ∀ i, Tendsto (fun n => un n (γ' n ζ)) (atTop ⊓ 𝓟 {n | idx' n = i})
      (𝓝 (u (S i ζ)))) :
    ∀ᶠ n in atTop, idx n ≠ idx' n := by
  classical
  have := hA.borderedRiemannSurface
  have := hA.compactSpace
  have hre : ∀ s : ℝ, (East.eastPoint s ζ).re ∈ Icc (0 : ℝ) 1 := fun s =>
    East.eastPoint_mem_strip s ((mem_ball_zero_iff.1 hζ.1).le.trans hR1) hζ.2
  have hP : ∀ i, S i ζ ∉ Pm ∪ Pp := fun i => ((hS i).lifts ζ hζ).1
  suffices h : ∀ i, ∀ᶠ n in atTop, idx n = i → idx' n ≠ i from
    (eventually_all.2 h).mono fun n hn e => hn (idx n) rfl e.symm
  intro i
  obtain ⟨N, -, hNo, hNm, hev⟩ := hA.exists_nhds_existsUnique D hb
    (by rw [StripCover.IsStripMap.completion_of_notMem (hP i), ((hS i).lifts ζ hζ).2]
        exact hO ζ hζ) (hsimple i) (hsep i) (univ_mem (f := 𝓝 (u (S i ζ))))
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 hev
  have h1 : ∀ᶠ n in atTop, idx n = i → un n (γ n ζ) ∈ N :=
    eventually_inf_principal.1 ((hlim i).eventually (hNo.mem_nhds hNm))
  have h2 : ∀ᶠ n in atTop, idx' n = i → un n (γ' n ζ) ∈ N :=
    eventually_inf_principal.1 ((hlim' i).eventually (hNo.mem_nhds hNm))
  filter_upwards [h1, h2, hlifts, hdef i, hpa] with n hn1 hn2 ⟨hγn, hγn', hne⟩ hd ha he he'
  refine hne ((hab ha (x := n) hpb.self_of_nhds).unique ⟨?_, hn1 he⟩ ⟨?_, hn2 he'⟩)
  all_goals rw [StripCover.IsStripMap.completion_of_notMem (hP i), hd]
  · rw [StripCover.IsStripMap.completion_of_notMem hγn.1, hγn.2]
  · rw [StripCover.IsStripMap.completion_of_notMem hγn'.1, hγn'.2]

end BorderedFloer.Isotopy.IsApproximationOn

