/-
The links drawn by a family of link pictures.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Kontsevich.Link.FamilyBasic
import Canon.Lemmas.Kontsevich.Plat.FamilyIsotopy
import Canon.Lemmas.Kontsevich.Plat.RealizeInj
import Canon.Lemmas.Kontsevich.Plat.RealizePresents

/-!
# The links of a family of link pictures

A family of link pictures with the properties of a family of Morse links is the family of
pictures of a smooth family of Morse links: the curves of `Canon.Lemmas.Kontsevich.Plat.Realize`,
run through with the period `2π`, are the components of a link at every time, and these links
depend smoothly on the time.  Consequently the link pictures at two times of an interval of such
a family present isotopic links.

## Main definitions

* `LinkPictureFamily.loop`: the closed curve of a component, with the period `2π`.
* `LinkPictureFamily.IsRealData.link`: the link drawn at a time.

## Main results

* `LinkPictureFamily.IsMorseLikeOn.exists_linkFamily`: a family of link pictures with the
  properties of a family of Morse links presents a smooth family of Morse links.
* `LinkPicture.IsMorseLike.exists_presents`: a link picture with the properties of the picture
  of a Morse link presents a Morse link.
* `LinkPictureFamily.IsMorseLikeOn.isotopicB`: Morse links presented by the link pictures at the
  two ends of such a family over the unit interval are isotopic.
-/

open scoped ContDiff Manifold

open Set Filter Topology

noncomputable section

namespace Kontsevich

namespace LinkInvariance

open Invariance

variable {k : ℕ}

namespace LinkPictureFamily

variable (F : LinkPictureFamily k)

/-- The closed curve of the component `i` at the time `u`, with the period `2π`: the curve of
the component, in which every edge has length one, run through at the constant speed at which
the whole component takes the time `2π`.  The base edge of the component `i` is `b i`. -/
def loop (f : Fin F.c → ℝ → ℝ → ℂ) (c : ℝ → ℝ) (b : Fin k → Fin F.c) (u : ℝ) (i : Fin k)
    (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  F.track f c i (b i) u (((F.order i).length : ℝ) * s / (2 * Real.pi))

variable {F} {f : Fin F.c → ℝ → ℝ → ℂ} {c : ℝ → ℝ} {i : Fin k}

/-- After as many edges as the component has, the curve of a component closes up. -/
theorem track_add_length {b : Fin F.c} (hnd : (F.order i).Nodup) (u x : ℝ) :
    F.track f c i b u (x + ((F.order i).length : ℝ)) = F.track f c i b u x := by
  have e1 : F.edgeAt i b (⌊x⌋ + ((F.order i).length : ℤ) - 1) = F.edgeAt i b (⌊x⌋ - 1) := by
    have h := edgeAt_add_mul_length hnd (b := b) (⌊x⌋ - 1) 1
    rw [one_mul] at h
    rw [← h]
    congr 1
    ring
  have e2 : F.edgeAt i b (⌊x⌋ + ((F.order i).length : ℤ)) = F.edgeAt i b ⌊x⌋ := by
    have h := edgeAt_add_mul_length hnd (b := b) ⌊x⌋ 1
    rwa [one_mul] at h
  unfold track
  rw [Int.fract_add_natCast, Int.floor_add_natCast, e1, e2]

/-- The closed curve of a component has the period `2π`. -/
theorem loop_periodic {b : Fin k → Fin F.c} (hnd : (F.order i).Nodup) (u : ℝ) :
    Function.Periodic (F.loop f c b u i) (2 * Real.pi) := by
  intro s
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hx : ((F.order i).length : ℝ) * (s + 2 * Real.pi) / (2 * Real.pi) =
      ((F.order i).length : ℝ) * s / (2 * Real.pi) + ((F.order i).length : ℝ) := by
    field_simp
  unfold loop
  rw [hx, track_add_length hnd]

namespace IsRealData

variable {Λ : Set ℝ} {δ : ℝ} {b : Fin k → Fin F.c}

/-- The closed curve of a component is smooth in the time and its parameter. -/
theorem contDiffAt_loop (h : F.IsRealData Λ f δ c) (hb : (F.order i).head? = some (b i))
    {u₀ : ℝ} (hu : u₀ ∈ Λ) (s₀ : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => F.loop f c b p.1 i p.2) (u₀, s₀) := by
  have hmap : ContDiffAt ℝ ∞
      (fun p : ℝ × ℝ => (p.1, ((F.order i).length : ℝ) * p.2 / (2 * Real.pi))) (u₀, s₀) :=
    contDiffAt_fst.prodMk ((contDiffAt_const.mul contDiffAt_snd).div_const _)
  exact ContDiffAt.comp (u₀, s₀) (g := fun p : ℝ × ℝ => F.track f c i (b i) p.1 p.2)
    (h.contDiffAt_track hb hu _) hmap

/-- The curve of a component at a time is smooth. -/
theorem contDiff_track (h : F.IsRealData Λ f δ c) (hb : (F.order i).head? = some (b i))
    {u : ℝ} (hu : u ∈ Λ) : ContDiff ℝ ∞ (F.track f c i (b i) u) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hmap : ContDiffAt ℝ ∞ (fun y : ℝ => (u, y)) x := contDiffAt_const.prodMk contDiffAt_id
  exact ContDiffAt.comp x (g := fun p : ℝ × ℝ => F.track f c i (b i) p.1 p.2)
    (h.contDiffAt_track hb hu x) hmap

/-- The closed curve of a component at a time is smooth. -/
theorem contDiff_loop (h : F.IsRealData Λ f δ c) (hb : (F.order i).head? = some (b i))
    {u : ℝ} (hu : u ∈ Λ) : ContDiff ℝ ∞ (F.loop f c b u i) := by
  have hmap : ContDiff ℝ ∞ (fun s : ℝ => ((F.order i).length : ℝ) * s / (2 * Real.pi)) :=
    (contDiff_const.mul contDiff_id).div_const _
  exact (h.contDiff_track hb hu).comp hmap

/-- The velocity of the closed curve of a component vanishes nowhere. -/
theorem deriv_loop_ne_zero (h : F.IsRealData Λ f δ c) (hb : (F.order i).head? = some (b i))
    {u : ℝ} (hu : u ∈ Λ) (s : ℝ) : deriv (F.loop f c b u i) s ≠ 0 := by
  have hℓ : (0 : ℝ) < ((F.order i).length : ℝ) := by
    exact_mod_cast length_order_pos_of_head hb
  have hd : DifferentiableAt ℝ (F.track f c i (b i) u)
      (((F.order i).length : ℝ) * s / (2 * Real.pi)) :=
    ((h.contDiff_track hb hu).differentiable (by simp)).differentiableAt
  have hin : HasDerivAt (fun s : ℝ => ((F.order i).length : ℝ) * s / (2 * Real.pi))
      (((F.order i).length : ℝ) / (2 * Real.pi)) s := by
    have h1 : HasDerivAt (fun s : ℝ => ((F.order i).length : ℝ) * s)
        (((F.order i).length : ℝ) * 1) s := (hasDerivAt_id s).const_mul _
    simpa using h1.div_const (2 * Real.pi)
  have hcomp := HasDerivAt.scomp s hd.hasDerivAt hin
  have heq : F.loop f c b u i =
      F.track f c i (b i) u ∘ fun s : ℝ => ((F.order i).length : ℝ) * s / (2 * Real.pi) := rfl
  rw [heq, hcomp.deriv]
  exact smul_ne_zero (div_pos hℓ (by positivity)).ne' (h.deriv_track_ne_zero hb hu _)

/-- The closed curves of the components meet only where they must: different components are
disjoint and each is injective modulo its period. -/
theorem loop_inj (h : F.IsRealData Λ f δ c) (hb : ∀ i, (F.order i).head? = some (b i)) {u : ℝ}
    (hu : u ∈ Λ) {i j : Fin k} {s t : ℝ} (hst : F.loop f c b u i s = F.loop f c b u j t) :
    i = j ∧ ∃ q : ℤ, s - t = q * (2 * Real.pi) := by
  obtain ⟨hij, q, hq⟩ := h.track_inj (hb i) (hb j) hu hst
  subst hij
  have hℓ : (0 : ℝ) < ((F.order i).length : ℝ) := by
    exact_mod_cast length_order_pos_of_head (hb i)
  refine ⟨rfl, q, ?_⟩
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have key : ((F.order i).length : ℝ) * (s - t) =
      ((F.order i).length : ℝ) * (q * (2 * Real.pi)) := by
    have h2 := congrArg (fun z : ℝ => z * (2 * Real.pi)) hq
    simp only [sub_mul, div_mul_cancel₀ _ hpi] at h2
    linarith
  exact mul_left_cancel₀ hℓ.ne' key

/-- The link drawn by a family of link pictures at a time: its components are the closed curves
of the components of the picture. -/
def link (h : F.IsRealData Λ f δ c) (hb : ∀ i, (F.order i).head? = some (b i)) {u : ℝ}
    (hu : u ∈ Λ) : Link3 k :=
  Knot.Link.ofContDiff (F.loop f c b u) (fun i => h.contDiff_loop (hb i) hu)
    (fun i => loop_periodic (h.morse.nodup_order i) u) (fun i s => h.deriv_loop_ne_zero (hb i) hu s)
    (fun _ _ _ _ hst => h.loop_inj hb hu hst)

/-- The picture at a time presents the link drawn at that time. -/
theorem presents_link (h : F.IsRealData Λ f δ c) (hb : ∀ i, (F.order i).head? = some (b i))
    {u : ℝ} (hu : u ∈ Λ) : (F.pic u).Presents (h.link hb hu) :=
  LinkPicture.presents_of_block (M := F.pic u) h.morse.nodup_order h.morse.mem_order fun i =>
    h.block_presents (hb i) hu _ fun _ => rfl

/-- The link drawn at a time is a Morse link. -/
theorem isMorse_link (h : F.IsRealData Λ f δ c) (hb : ∀ i, (F.order i).head? = some (b i))
    {u : ℝ} (hu : u ∈ Λ) : (h.link hb hu).IsMorse :=
  h.isMorse_of_track hu _ b hb fun _ _ => rfl

end IsRealData

variable {Λ : Set ℝ}

/-- A family of link pictures with the properties of a family of Morse links, over an open set
of times, has the data from which its links are drawn: the constant of the profile is the size
of the charts at the critical points. -/
theorem IsMorseLikeOn.exists_isRealData (hΛ : IsOpen Λ) (h : F.IsMorseLikeOn Λ) :
    ∃ (f : Fin F.c → ℝ → ℝ → ℂ) (δ : ℝ), F.IsRealData Λ f δ fun _ => δ := by
  obtain ⟨f, δ, htip⟩ := h.exists_isTipData
  exact ⟨f, δ,
    { isOpen := hΛ
      morse := h
      tips := htip
      smooth_c := contDiffOn_const
      c_pos := fun _ _ => htip.1
      c_le := fun u hu e => ((htip.2.1 e).2 u hu).2.1.le }⟩

/-- **A family of link pictures with the properties of a family of Morse links is one.**  Over an
open set `Λ` of times, if no component is without edges, there are links `G u`, jointly smooth in
the time `u ∈ Λ` and the parameter of the circles, such that for every `u ∈ Λ` the link `G u` is
a Morse link presented by the link picture at the time `u`. -/
theorem IsMorseLikeOn.exists_linkFamily (hΛ : IsOpen Λ) (h : F.IsMorseLikeOn Λ)
    (hne : ∀ i, F.order i ≠ []) :
    ∃ G : ℝ → Link3 k,
      (∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => G p.1 i p.2) (Λ ×ˢ Set.univ)) ∧
        ∀ u ∈ Λ, (F.pic u).Presents (G u) ∧ (G u).IsMorse := by
  classical
  obtain ⟨f, δ, hreal⟩ := h.exists_isRealData hΛ
  have hbex : ∀ i, ∃ b, (F.order i).head? = some b := by
    intro i
    cases hl : F.order i with
    | nil => exact absurd hl (hne i)
    | cons a l => exact ⟨a, rfl⟩
  choose b hb using hbex
  refine ⟨fun u => if hu : u ∈ Λ then hreal.link hb hu else Knot.trivialLink k, ?_, ?_⟩
  · intro i p hp
    have hev : (fun p : ℝ × ℝ =>
        (if hu : p.1 ∈ Λ then hreal.link hb hu else Knot.trivialLink k) i p.2) =ᶠ[𝓝 p]
        fun p => F.loop f (fun _ => δ) b p.1 i p.2 := by
      filter_upwards [continuousAt_fst.eventually (hΛ.mem_nhds hp.1)] with q hq
      have hq' : q.1 ∈ Λ := hq
      simp only [dif_pos hq']
      rfl
    exact ((hreal.contDiffAt_loop (hb i) hp.1 p.2).congr_of_eventuallyEq hev).contDiffWithinAt
  · intro u hu
    simp only [dif_pos hu]
    exact ⟨hreal.presents_link hb hu, hreal.isMorse_link hb hu⟩

end LinkPictureFamily

/-- **A link picture with the properties of the picture of a Morse link is one.**  If no
component is without edges, the link picture presents a Morse link. -/
theorem LinkPicture.IsMorseLike.exists_presents {M : LinkPicture k} (h : M.IsMorseLike)
    (hne : ∀ i, M.order i ≠ []) : ∃ L : Link3 k, M.Presents L ∧ L.IsMorse := by
  obtain ⟨G, -, hG⟩ := h.const.exists_linkFamily isOpen_univ hne
  exact ⟨G 0, hG 0 (mem_univ 0)⟩

namespace LinkPictureFamily

variable {F : LinkPictureFamily k} {Λ : Set ℝ}

/-- **Link pictures joined by a family present isotopic links.**  Let a family of link pictures
have the properties of a family of Morse links over an open set of times that contains the unit
interval, no component being without edges.  Then a Morse link presented by the link picture at
the time `0` is isotopic to a Morse link presented by the link picture at the time `1`. -/
theorem IsMorseLikeOn.isotopicB (hΛ : IsOpen Λ) (h01 : Set.Icc (0 : ℝ) 1 ⊆ Λ)
    (h : F.IsMorseLikeOn Λ) (hne : ∀ i, F.order i ≠ []) {L L' : Link3 k}
    (hL : (F.pic 0).Presents L) (hL' : (F.pic 1).Presents L') (hM : L.IsMorse)
    (hM' : L'.IsMorse) : L.IsotopicB L' := by
  obtain ⟨G, hG, hpres⟩ := h.exists_linkFamily hΛ hne
  have h0 : (0 : ℝ) ∈ Λ := h01 ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Λ := h01 ⟨zero_le_one, le_rfl⟩
  exact LinkPictureFamily.PresentsOn.isotopicB (fun u hu => (hpres u hu).1) h01 hG
    (hpres 0 h0).2 (hpres 1 h1).2 hL hL' hM hM'

end LinkPictureFamily

end LinkInvariance

end Kontsevich

end
