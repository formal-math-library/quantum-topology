import Canon.Lemmas.BordismPresentation.StringNet.Closed.KernelInclusion
import Canon.Lemmas.BordismPresentation.StringNet.Closed.Recentre
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.LocalityDisc
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Columns

/-!
# Filling a puncture in identifies the two sides of it

The string nets of a surface are those of the surface without finitely many points, modulo the
differences of two graphs one strand of which passes one of the points on the right and on the
left.  A local function that does not see on which side strands pass takes one value on graphs
that agree outside a disc round the point and have one value in it: the crossings of the line
from the point to the side of the disc are moved to the other side one after another.  For the
operator of a small weighted loop this is
`BordismPresentation.StringNets.plaquette_netClass_eq_of_hasValue`.

## Main definitions and results

* `FurtherNotions.FilledPuncture.IsPassage`: one strand moved past a puncture.
* `FurtherNotions.FilledPuncture.eq_of_hasValue`: what a function that does not see the side sees.
* `FurtherNotions.FilledPuncture.ker_inclusion`: the kernel of filling the punctures in.
-/

namespace FurtherNotions.FilledPuncture

open CategoryTheory MonoidalCategory Filter Topology
open Set hiding inclusion
open BordismPresentation.StringNet BordismPresentation.StringNets
open scoped Manifold ComplexConjugate

universe w z s v u

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {P Q U : Set S} {g : ℂ → S}

/-- The graph `G'` is the graph `G` with a strand moved past the puncture `p`: the two agree
outside a disc with its centre at `p` and no other puncture in it, and in the disc each is one
strand between the middles of the bottom and the top, with one colour and direction, bent to the
right of `p` in `G` and to the left of `p` in `G'`. -/
def IsPassage {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (P : Set S) (p : S) (G G' : ColouredGraph C σ U) : Prop :=
  ∃ (h : ℂ → S) (a : C × Bool), IsEmbeddedDisc σ univ h ∧ h squareCentre = p ∧
    h '' unitSquare ∩ P = {p} ∧ G.AgreeOutside G'.toGraphData (h '' unitSquare) ∧
    IsStrand G.toGraphData h unitSquare (cond a.2 ⟨1 / 2, 0⟩ ⟨1 / 2, 1⟩) ⟨7 / 8, 1 / 2⟩
      (cond a.2 ⟨1 / 2, 1⟩ ⟨1 / 2, 0⟩) a.1 ∧
    IsStrand G'.toGraphData h unitSquare (cond a.2 ⟨1 / 2, 0⟩ ⟨1 / 2, 1⟩) ⟨1 / 8, 1 / 2⟩
      (cond a.2 ⟨1 / 2, 1⟩ ⟨1 / 2, 0⟩) a.1

/-- A passage changes nothing outside its disc: there each of the two graphs has all the points of
the other. -/
theorem IsPassage.exists_support_sdiff_eq [T2Space S] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [RightRigidCategory C] {p : S} {G G' : ColouredGraph C σ U}
    (h : IsPassage P p G G') :
    ∃ K : Set S, IsCompact K ∧ K ∩ P = {p} ∧ G.support \ K = G'.support \ K := by
  obtain ⟨h, -, hd, -, hP, hag, -⟩ := h
  have hK := isCompact_unitSquare.image_of_continuousOn (continuousOn_disc hd)
  exact ⟨_, hK, hP, Subset.antisymm
    (fun x hx => ⟨support_sdiff_subset hK.isClosed hag.1 hx, hx.2⟩)
    fun x hx => ⟨support_sdiff_subset hK.isClosed hag.2 hx, hx.2⟩⟩

variable [T2Space S] {k : Type w} [Field k] {D : Type u} [Category.{v} D] [Preadditive D]
  [Linear k D] [MonoidalCategory D] [RigidCategory D] [PivotalCategoryB D] {M : Type z}
  [AddCommGroup M] [Module k M] {f : ColouredGraph D σ Pᶜ → M}

/-- **One crossing is moved past the centre.**  Of two graphs that agree outside a compact part of
the open square the first is in general position with the two halves; the crossing of the second
on the right of the centre that is nearest to it is outside that part. -/
theorem exists_isPassage (hC : IsUnitCentral D) (hf : IsLocalIn k Qᶜ f) (hQ : Q.Finite)
    (hPQ : P ⊆ Q) {p : S} (hpP : p ∈ P)
    (hd : IsEmbeddedDisc σ univ g) (hc : g squareCentre = p) (hgQ : g '' unitSquare ∩ Q = {p})
    {G₀ G : ColouredGraph D σ Pᶜ}
    (ht₁ : IsTransverse G₀.toGraphData g (unitSquare ∩ lowerSide Complex.I (1 / 2)))
    (ht₂ : IsTransverse G₀.toGraphData g (unitSquare ∩ upperSide Complex.I (1 / 2)))
    {K : Set ℂ} (hK : IsCompact K) (hKs : K ⊆ openUnitSquare)
    (hag : G₀.AgreeOutside G.toGraphData (g '' K)) {z : ℂ}
    (hz : z ∈ segment ℝ squareCentre rightMiddle) (hz1 : z.re < 1) (hzG : g z ∈ G.support)
    (hzK : z ∉ K)
    (hnear : ∀ y ∈ segment ℝ squareCentre rightMiddle, y.re < z.re → g y ∉ G.support)
    (hfin : {y ∈ segment ℝ squareCentre rightMiddle | g y ∈ G.support}.Finite) :
    ∃ (G₁ G' : ColouredGraph D σ Pᶜ) (K' : Set ℂ),
      f G = f G₁ ∧ IsPassage Q p G₁ G' ∧ IsCompact K' ∧ K' ⊆ openUnitSquare ∧
      G₀.AgreeOutside G'.toGraphData (g '' K') ∧
      (∀ L c, HasValue G.toGraphData g unitSquare L c →
        HasValue G'.toGraphData g unitSquare L c) ∧
      (∀ y ∈ segment ℝ squareCentre rightMiddle, g y ∈ G'.support → g y ∈ G.support ∧ y ≠ z) ∧
      ∀ y ∈ segment ℝ squareCentre rightMiddle, g y ∈ G.support → y ∈ K' → y = z ∨ y ∈ K := by
  classical
  set mL : ℂ := ⟨1 / 8, 1 / 2⟩ with hmL
  set mR : ℂ := ⟨7 / 8, 1 / 2⟩ with hmR
  have hrM : rightMiddle ∈ unitSquare := ⟨⟨by norm_num, le_rfl⟩, by norm_num, by norm_num⟩
  have hcS : squareCentre ∈ unitSquare := interior_subset squareCentre_mem_interior
  have hsegS : segment ℝ squareCentre rightMiddle ⊆ unitSquare :=
    isPiece_unitSquare.convex.segment_subset hcS hrM
  have hline : ∀ y ∈ segment ℝ squareCentre rightMiddle, y.im = 1 / 2 ∧ 1 / 2 ≤ y.re := by
    intro y hy
    obtain ⟨t, ht, rfl⟩ := mem_segment_iff_exists.1 hy
    constructor
    · simp; ring
    · simp; linarith [ht.1]
  obtain ⟨hzi, hz2⟩ := hline z hz
  have hzc : z ≠ squareCentre := fun e =>
    (disjoint_support_of_compl G).le_bot ⟨hzG, by rwa [e, hc]⟩
  have hzc' : 1 / 2 < z.re := hz2.lt_of_ne fun e => hzc (Complex.ext e.symm hzi)
  have hzo : z ∈ openUnitSquare :=
    ⟨⟨by linarith, hz1⟩, by rw [hzi]; norm_num, by rw [hzi]; norm_num⟩
  have hKS : K ⊆ unitSquare := hKs.trans openUnitSquare_subset
  have hgK : IsClosed (g '' K) :=
    (hK.image_of_continuousOn ((continuousOn_disc hd).mono hKS)).isClosed
  have hoffK : ∀ y ∈ unitSquare, y ∉ K → g y ∉ g '' K := fun y hy hyK ⟨w, hw, e⟩ =>
    hyK (hd.injOn (hKS hw) hy e ▸ hw)
  have hzG₀ : g z ∈ G₀.support :=
    support_sdiff_subset hgK hag.2 ⟨hzG, hoffK z (hsegS hz) hzK⟩
  -- a parallelogram round the crossing
  set Z : Set ℂ :=
    {y | (y ∈ segment ℝ squareCentre rightMiddle ∧ g y ∈ G.support) ∧ y ≠ z}
  set O : Set ℂ := openUnitSquare ∩ {y | 1 / 2 < y.re} ∩ Kᶜ ∩ Zᶜ with hO
  obtain ⟨A, hA, hAO, hAim, hAre, m, a, hm, hmi, hAm, hstr⟩ :=
    exists_crossingDisc G₀ hd ht₁ ht₂ (hsegS hz) hzi hzG₀
      (((isOpen_openUnitSquare.inter (isOpen_lt continuous_const Complex.continuous_re)).inter
        hK.isClosed.isOpen_compl).inter
        (hfin.subset fun y hy => hy.1 : Z.Finite).isClosed.isOpen_compl)
      (fun y hy => openUnitSquare_subset hy.1.1.1)
      ⟨⟨⟨hzo, hzc'⟩, hzK⟩, fun h => h.2 rfl⟩
  have hAs : ∀ w ∈ unitSquare, A w ∈ openUnitSquare ∧ 1 / 2 < (A w).re ∧ A w ∉ K ∧ A w ∉ Z :=
    fun w hw => ⟨(hAO ⟨w, hw, rfl⟩).1.1.1, (hAO ⟨w, hw, rfl⟩).1.1.2, (hAO ⟨w, hw, rfl⟩).1.2,
      (hAO ⟨w, hw, rfl⟩).2⟩
  have hAS : A '' unitSquare ⊆ unitSquare := fun y ⟨w, hw, e⟩ =>
    e ▸ openUnitSquare_subset (hAs w hw).1
  have hAinj : Function.Injective A := (AffineMap.linear_injective_iff A).1
    (LinearMap.equivOfDetNeZero A.linear hA.ne').injective
  set h₀ : ℂ → S := g ∘ A with hh₀
  have hd₀' : IsEmbeddedDisc σ univ h₀ :=
      isEmbeddedDisc_comp_affine hd A hA (mapsTo_iff_image_subset.2 hAS)
  have hd₀ : IsEmbeddedDisc σ Qᶜ h₀ := by
    refine ⟨hd₀'.isPLMap, hd₀'.injOn, fun w hw hwP => ?_, hd₀'.positive⟩
    have h1 : g (A w) = g squareCentre :=
      (hgQ.subset ⟨mem_image_of_mem g (hAS (mem_image_of_mem A hw)), hwP⟩).trans hc.symm
    have h2 := (hAs w hw).2.1
    rw [hd.injOn (hAS (mem_image_of_mem A hw)) hcS h1] at h2
    exact lt_irrefl _ h2
  have hh₀K : ∀ w ∈ unitSquare, h₀ w ∉ g '' K := fun w hw =>
    hoffK _ (hAS (mem_image_of_mem A hw)) (hAs w hw).2.2.1
  -- the strand in the second graph
  have hends : ∀ b : Bool, (cond b ⟨1 / 2, 0⟩ ⟨1 / 2, 1⟩ : ℂ) ∈
      ({⟨1 / 2, 0⟩, ⟨1 / 2, 1⟩} : Set ℂ) ∧ (cond b ⟨1 / 2, 1⟩ ⟨1 / 2, 0⟩ : ℂ) ∈
      ({⟨1 / 2, 0⟩, ⟨1 / 2, 1⟩} : Set ℂ) := fun b => by cases b <;> simp
  set e₁ : ℂ := cond a.2 ⟨1 / 2, 0⟩ ⟨1 / 2, 1⟩ with he₁
  set e₂ : ℂ := cond a.2 ⟨1 / 2, 1⟩ ⟨1 / 2, 0⟩ with he₂
  have hmid : ∀ {n w : ℂ}, n.im = 1 / 2 → w ∈ segment ℝ e₁ n ∪ segment ℝ n e₂ → w.im = 1 / 2 →
      w = n := fun hn hw hwi => eq_of_mem_bend (hends a.2).1 (hends a.2).2 hn hw hwi
  have hstrG : IsStrand G.toGraphData h₀ unitSquare e₁ m e₂ a.1 := by
    refine hstr.transfer G₀ G isPiece_unitSquare hag.1 (fun w hw _ _ => hh₀K w ?_) ?_ ?_
    · exact hstr.segments_subset isPiece_unitSquare hw
    · rintro x ⟨hx, w, hw, rfl⟩
      exact hstr.support_subset
        ⟨support_sdiff_subset hgK hag.2 ⟨hx, hh₀K w hw⟩, w, hw, rfl⟩
    · refine disjoint_left.2 ?_
      rintro _ ⟨v, rfl⟩ ⟨w, hw, hwv⟩
      obtain ⟨v', hv', -⟩ := hag.2.2 v (hwv ▸ hh₀K w hw)
      exact disjoint_left.1 hstr.disjoint_vertex ⟨v', hv'⟩ ⟨w, hw, hwv⟩
  -- the bend goes to the right
  have hmRI : mR.re ∈ Icc (1 / 8 : ℝ) (7 / 8) := ⟨by norm_num [hmR], le_rfl⟩
  have hmLI : mL.re ∈ Icc (1 / 8 : ℝ) (7 / 8) := ⟨le_rfl, by norm_num [hmL]⟩
  have hint : ∀ {n : ℂ}, n.re ∈ Icc (1 / 8 : ℝ) (7 / 8) → n.im = 1 / 2 →
      n ∈ interior unitSquare := fun {n} hn hi => by
    rw [interior_unitSquare]
    exact ⟨⟨by linarith [hn.1], by linarith [hn.2]⟩, by rw [hi]; norm_num, by rw [hi]; norm_num⟩
  obtain ⟨φ₁, hφ₁, hφ₁out, hag₁, hstr₁⟩ := hstrG.exists_bend G hd₀' (hends a.2).1
    (hends a.2).2 hm hmi hmRI rfl
  have hP₁ : MapsTo φ₁ Pᶜ Pᶜ := fun x hx hxP => hx (by
    have : φ₁ (φ₁ x) = φ₁ x := hφ₁out _ fun ⟨w, hw, e⟩ =>
      hd₀.mapsTo (openUnitSquare_subset hw) (e ▸ hPQ hxP)
    exact φ₁.injective this ▸ hxP)
  let G₁ : ColouredGraph D σ Pᶜ := mapGraph hφ₁ hP₁ G
  -- the centre of the window is the puncture
  set M := A squareCentre with hM
  have hMi : M.im = 1 / 2 := (hAim _).2 rfl
  have hMre : M.re < (A mR).re := hAre _ _ rfl (by norm_num [hmR])
  have hfree₁ : ∀ y ∈ segment ℝ M squareCentre, g y ∉ G₁.support := by
    intro y hy hyG
    obtain ⟨t, ht, rfl⟩ := mem_segment_iff_exists.1 hy
    set y := ((1 - t : ℝ) : ℂ) * M + (t : ℂ) * squareCentre with hy'
    have hyi : y.im = 1 / 2 := by simp [hy', hMi]; ring
    have hMh : 1 / 2 < M.re := (hAs _ hcS).2.1
    have hyre : y.re ∈ Icc (1 / 2) M.re := by
      simp [hy']
      constructor <;> nlinarith [ht.1, ht.2]
    have hM1 : M.re < 1 := (hAs _ hcS).1.1.2
    have hyseg : y ∈ segment ℝ squareCentre rightMiddle :=
      mem_segment_of_im_eq rfl hyi hyre.1 (by simpa using hyre.2.trans hM1.le)
    by_cases hyA : g y ∈ h₀ '' unitSquare
    · obtain ⟨w, hw, hwy⟩ := hstr₁.support_subset ⟨hyG, hyA⟩
      have hwS := hstr₁.segments_subset isPiece_unitSquare hw
      have hAw : A w = y := hd.injOn (hAS (mem_image_of_mem A hwS)) (hsegS hyseg) hwy
      have hwm : w = mR := hmid rfl hw ((hAim w).1 (hAw ▸ hyi))
      rw [hwm] at hAw
      rw [← hAw] at hyre
      linarith [hyre.2]
    · have hyG' : g y ∈ G.support := support_sdiff_subset
        ((isCompact_unitSquare.image_of_continuousOn (continuousOn_disc hd₀)).isClosed)
        hag₁.2 ⟨hyG, hyA⟩
      have hzm : z.re ≤ y.re := not_lt.1 fun hlt => hnear y hyseg hlt hyG'
      -- then the crossing would be in the parallelogram
      refine hyA ?_
      obtain ⟨w, hw, hwy⟩ : ∃ w ∈ unitSquare, A w = y := by
        refine (?_ : y ∈ A '' unitSquare)
        refine ((isPiece_unitSquare.convex.affine_image A).segment_subset
          ⟨m, interior_subset (hint hm hmi), hAm⟩ ⟨squareCentre, hcS, rfl⟩) ?_
        exact mem_segment_of_im_eq (hMi.trans hzi.symm) (hyi.trans hzi.symm) hzm hyre.2
      exact ⟨w, hw, congrArg g hwy⟩
  obtain ⟨F, ψ, hF, hψ, hFM, hFim', hψin, hψfix, hFfix⟩ :=
    exists_recentre G₁ hd (hAs _ hcS).1 hMi hfree₁
  set h : ℂ → S := ψ ∘ h₀ with hh
  have hhS : ∀ w ∈ unitSquare, h w = g (F (A w)) := fun w hw =>
    hψin _ (hAS (mem_image_of_mem A hw))
  have hFA : ∀ w ∈ unitSquare, F (A w) ∈ openUnitSquare := fun w hw =>
    (hF.isSquareMove.mapsTo F.injective).1 (hAs w hw).1
  have hdh : IsEmbeddedDisc σ univ h := (hψ.disc hd₀').mono (subset_univ _)
  have hhc : h squareCentre = p := by rw [hhS _ hcS, hFM, hc]
  have hhQ : h '' unitSquare ∩ Q = {p} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨_, hcS, hhc⟩, hPQ hpP⟩)
    rintro _ ⟨⟨w, hw, rfl⟩, hwP⟩
    rw [hhS w hw] at hwP ⊢
    exact hgQ.subset ⟨mem_image_of_mem g (openUnitSquare_subset (hFA w hw)), hwP⟩
  have hstrh : IsStrand G₁.toGraphData h unitSquare e₁ mR e₂ a.1 :=
    hstr₁.comp_left ψ.injective hψfix
  -- the bend goes to the left
  let G₁' : ColouredGraph D σ univ := G₁.ofSubset (subset_univ _)
  obtain ⟨φ₂, hφ₂, hφ₂out, hag₂, hstr₂⟩ := hstrh.exists_bend G₁' hdh (hends a.2).1
    (hends a.2).2 hmRI rfl hmLI rfl
  have hdisj : Disjoint (mapGraph hφ₂ (mapsTo_univ φ₂ univ) G₁').support P := by
    refine disjoint_left.2 fun x hx hxP => ?_
    by_cases hxh : x ∈ h '' unitSquare
    · obtain ⟨w, hw, hwx⟩ := hstr₂.support_subset ⟨hx, hxh⟩
      have hwS := hstr₂.segments_subset isPiece_unitSquare hw
      have hwc : w = squareCentre := hdh.injOn hwS hcS
        (hwx.trans ((hhQ.subset ⟨hxh, hPQ hxP⟩).trans hhc.symm))
      have := congrArg Complex.re (hmid (w := w) (n := mL) rfl hw (hwc ▸ rfl))
      rw [hwc] at this
      norm_num [hmL] at this
    · exact (disjoint_support_of_compl G₁).le_bot ⟨support_sdiff_subset
        ((isCompact_unitSquare.image_of_continuousOn (continuousOn_disc hdh)).isClosed)
        hag₂.2 ⟨hx, hxh⟩, hxP⟩
  obtain ⟨G', hG'⟩ := exists_graph_compl _ (hQ.subset hPQ) hdisj
  have hG'd : G'.toGraphData = mapData φ₂ G₁.toGraphData := hG'
  have hag₂' : G₁.AgreeOutside G'.toGraphData (h '' unitSquare) := hG'd ▸ hag₂
  have hstr' : IsStrand G'.toGraphData h unitSquare e₁ mL e₂ a.1 := hG'd ▸ hstr₂
  have hclass : f G = f G₁ := hf.eq_of_hasValue hd₀ hstrG.hasValue hstr₁.hasValue hag₁
  set K' := K ∪ A '' unitSquare ∪ F '' (A '' unitSquare) with hK'
  have hAc : IsCompact (A '' unitSquare) :=
    isCompact_unitSquare.image A.continuous_of_finiteDimensional
  refine ⟨G₁, G', K', hclass, ⟨h, a, hdh, hhc, hhQ, hag₂', hstrh, hstr'⟩,
    (hK.union hAc).union (hAc.image F.continuous), ?_, ?_, fun L c hv => ?_,
    fun y hy hyG => ?_, fun y hy hyG hyK => ?_⟩
  · rintro y ((hy | ⟨w, hw, rfl⟩) | ⟨_, ⟨w, hw, rfl⟩, rfl⟩)
    exacts [hKs hy, (hAs w hw).1, hFA w hw]
  · refine AgreeOutside.trans (agreeOutside_mono (image_mono ?_) hag)
      (AgreeOutside.trans (agreeOutside_mono ?_ hag₁) (agreeOutside_mono ?_ hag₂'))
    · exact subset_union_left.trans subset_union_left
    · rw [hh₀, image_comp]
      exact image_mono (subset_union_right.trans subset_union_left)
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨F (A w), .inr ⟨A w, mem_image_of_mem A hw, rfl⟩, (hhS w hw).symm⟩
  · exact hasValue_of_agreeOutside_disc hC G₁ G' hd hdh
      (by rintro _ ⟨w, hw, rfl⟩; exact ⟨_, openUnitSquare_subset (hFA w hw), (hhS w hw).symm⟩)
      (by
        rintro _ ⟨w, hw, rfl⟩
        exact ⟨_, hFA w (openUnitSquare_subset hw), (hhS w (openUnitSquare_subset hw)).symm⟩)
      hag₂' hstrh.hasValue hstr'.hasValue
      (hasValue_of_agreeOutside_disc hC G G₁ hd hd₀'
        (by rw [hh₀, image_comp]; exact image_mono hAS)
        (by
          rintro _ ⟨w, hw, rfl⟩
          exact ⟨_, (hAs w (openUnitSquare_subset hw)).1, rfl⟩)
        hag₁ hstrG.hasValue hstr₁.hasValue hv)
  · have hyS := hsegS hy
    obtain ⟨hyi, hy2⟩ := hline y hy
    have hnh : g y ∉ h '' unitSquare := fun hmem => by
      obtain ⟨w, hw, hwy⟩ := hstr'.support_subset ⟨hyG, hmem⟩
      have hwS := hstr'.segments_subset isPiece_unitSquare hw
      rw [hhS w hwS] at hwy
      have hFw := hd.injOn (openUnitSquare_subset (hFA w hwS)) hyS hwy
      have hwm : w = mL := hmid rfl hw ((hAim w).1 (by rw [← hFim' (A w), hFw, hyi]))
      subst hwm
      have := hF.re_lt_re hFim' (hAre mL squareCentre rfl (by norm_num [hmL]))
        (((hAim mL).2 rfl).trans ((hAim squareCentre).2 rfl).symm)
      rw [← hM, hFM, hFw, show squareCentre.re = 1 / 2 from rfl] at this
      linarith
    have hyG₁ : g y ∈ G₁.support := support_sdiff_subset
      ((isCompact_unitSquare.image_of_continuousOn (continuousOn_disc hdh)).isClosed)
      hag₂'.2 ⟨hyG, hnh⟩
    have hn₀ : g y ∉ h₀ '' unitSquare := fun hmem => by
      obtain ⟨w, hw, hwy⟩ := hmem
      exact hnh ⟨w, hw, (congrArg ψ hwy).trans (hψfix _ hyG₁)⟩
    refine ⟨support_sdiff_subset ((isCompact_unitSquare.image_of_continuousOn
      (continuousOn_disc hd₀)).isClosed) hag₁.2 ⟨hyG₁, hn₀⟩, fun e => hn₀ ?_⟩
    exact ⟨m, interior_subset (hint hm hmi), by rw [e]; exact congrArg g hAm⟩
  · by_contra hne
    push Not at hne
    have hyA : y ∉ A '' unitSquare := fun ⟨w, hw, e⟩ => (hAs w hw).2.2.2 (e ▸ ⟨⟨hy, hyG⟩, hne.1⟩)
    rcases hyK with (hyK | hyK) | ⟨x, hx, hxy⟩
    · exact hne.2 hyK
    · exact hyA hyK
    · have hn₀ : g y ∉ h₀ '' unitSquare := fun ⟨w, hw, e⟩ =>
        hyA ⟨w, hw, hd.injOn (hAS (mem_image_of_mem A hw)) (hsegS hy) e⟩
      have hyG₁ : g y ∈ G₁.support := support_sdiff_subset ((isCompact_unitSquare
        |>.image_of_continuousOn (continuousOn_disc hd₀)).isClosed) hag₁.1 ⟨hyG, hn₀⟩
      have hFy : F y = y := hFfix y (hsegS hy) hyG₁
      exact hyA (F.injective (hxy.trans hFy.symm) ▸ hx)

/-- The crossings on the right of the centre are moved to the other side one after another. -/
theorem exists_free (hC : IsUnitCentral D) (hf : IsLocalIn k Qᶜ f) (hQ : Q.Finite) (hPQ : P ⊆ Q)
    {p : S} (hp : p ∈ P) (hpass : ∀ G G' : ColouredGraph D σ Pᶜ, IsPassage Q p G G' → f G = f G')
    (hd : IsEmbeddedDisc σ univ g) (hc : g squareCentre = p) (hgQ : g '' unitSquare ∩ Q = {p})
    (G : ColouredGraph D σ Pᶜ)
    (ht₁ : IsTransverse G.toGraphData g (unitSquare ∩ lowerSide Complex.I (1 / 2)))
    (ht₂ : IsTransverse G.toGraphData g (unitSquare ∩ upperSide Complex.I (1 / 2)))
    (hr : g rightMiddle ∉ G.support) {L : List (Leg D)} {c : 𝟙_ D ⟶ legsObj L}
    (hv : HasValue G.toGraphData g unitSquare L c) :
    ∃ G' : ColouredGraph D σ Pᶜ, G.AgreeOutside G'.toGraphData (g '' unitSquare) ∧
      f G = f G' ∧ HasValue G'.toGraphData g unitSquare L c ∧
      Disjoint (g '' segment ℝ squareCentre rightMiddle) G'.support := by
  classical
  have hrM : rightMiddle ∈ unitSquare := ⟨⟨by norm_num, le_rfl⟩, by norm_num, by norm_num⟩
  have hsegS : segment ℝ squareCentre rightMiddle ⊆ unitSquare :=
    isPiece_unitSquare.convex.segment_subset (interior_subset squareCentre_mem_interior) hrM
  let Z : ColouredGraph D σ Pᶜ → Set ℂ := fun H =>
    {y ∈ segment ℝ squareCentre rightMiddle | g y ∈ H.support}
  suffices h : ∀ n, ∀ (H : ColouredGraph D σ Pᶜ) (K : Set ℂ), IsCompact K → K ⊆ openUnitSquare →
      G.AgreeOutside H.toGraphData (g '' K) →
      f G = f H → HasValue H.toGraphData g unitSquare L c → (Z H).Finite → (∀ y ∈ Z H, y ∉ K) →
      (Z H).ncard = n →
      ∃ G' : ColouredGraph D σ Pᶜ, G.AgreeOutside G'.toGraphData (g '' unitSquare) ∧
        f G = f G' ∧ HasValue G'.toGraphData g unitSquare L c ∧
        Disjoint (g '' segment ℝ squareCentre rightMiddle) G'.support by
    refine h _ G ∅ isCompact_empty (empty_subset _) (agreeOutside_self G _) rfl hv ?_
      (fun y _ => notMem_empty y) rfl
    refine (finite_frontier_support G hd
      (isPiece_unitSquare.inter_lowerSide Complex.I (1 / 2)) ht₁).subset fun y hy => ⟨?_, hy.2⟩
    refine mem_frontier_inter_lowerSide Complex.I_ne_zero (hsegS hy.1) ?_
    obtain ⟨t, -, rfl⟩ := mem_segment_iff_exists.1 hy.1
    simp
    ring
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro H K hK hKs hag hfH hvH hfin hout hn
  have hK' : g '' K ⊆ g '' unitSquare := image_mono (hKs.trans openUnitSquare_subset)
  rcases (Z H).eq_empty_or_nonempty with he | hne
  · refine ⟨H, agreeOutside_mono hK' hag, hfH, hvH, disjoint_left.2 ?_⟩
    rintro _ ⟨y, hy, rfl⟩ hyG
    exact (he.subset (show y ∈ Z H from ⟨hy, hyG⟩) : y ∈ (∅ : Set ℂ))
  obtain ⟨z, hzm, hmin⟩ := hfin.toFinset.exists_min_image Complex.re
    (hfin.toFinset_nonempty.2 hne)
  obtain ⟨hz, hzG⟩ := hfin.mem_toFinset.1 hzm
  have hzK := hout z ⟨hz, hzG⟩
  have hgK : IsClosed (g '' K) := (hK.image_of_continuousOn
    ((continuousOn_disc hd).mono (hKs.trans openUnitSquare_subset))).isClosed
  have hz1 : z.re < 1 := by
    refine (hsegS hz).1.2.lt_of_ne fun e => hr ?_
    have : z = rightMiddle := by
      obtain ⟨t, -, rfl⟩ := mem_segment_iff_exists.1 hz
      apply Complex.ext
      · simpa using e
      · simp; ring
    refine this ▸ support_sdiff_subset hgK hag.2 ⟨hzG, fun ⟨w, hw, hwz⟩ => hzK ?_⟩
    exact hd.injOn (openUnitSquare_subset (hKs hw)) (hsegS hz) hwz ▸ hw
  obtain ⟨H₁, H', K', hcl, hmove, hK'c, hK's, hag', hv', hsub, hold⟩ := exists_isPassage hC hf hQ
    hPQ hp hd hc hgQ ht₁ ht₂ hK hKs hag hz hz1 hzG hzK
    (fun y hy hlt hyG => (hmin y (hfin.mem_toFinset.2 ⟨hy, hyG⟩)).not_gt hlt) hfin
  have hss : Z H' ⊆ Z H \ {z} := fun y hy =>
    ⟨⟨hy.1, (hsub y hy.1 hy.2).1⟩, (hsub y hy.1 hy.2).2⟩
  have hfin' : (Z H').Finite := hfin.sdiff.subset hss
  refine ih (Z H').ncard (hn ▸ Set.ncard_lt_ncard ⟨fun y hy => (hss hy).1, fun h => ?_⟩ hfin) H'
    K' hK'c hK's hag' (hfH.trans (hcl.trans (hpass _ _ hmove))) (hv' L c hvH) hfin'
    (fun y hy hyK => ?_) rfl
  · exact (hss (h ⟨hz, hzG⟩)).2 rfl
  · rcases hold y hy.1 (hsub y hy.1 hy.2).1 hyK with e | e
    exacts [(hsub y hy.1 hy.2).2 e, hout y ⟨hy.1, (hsub y hy.1 hy.2).1⟩ e]

/-- **What is in a small disc does not matter** but for its value to a local function that does
not see on which side of the puncture a strand passes: it takes one value on two graphs that agree
outside a disc round the puncture, are in general position with its two halves and have one value
in it. -/
theorem eq_of_hasValue (hC : IsUnitCentral D) (hf : IsLocalIn k Qᶜ f) (hQ : Q.Finite) (hPQ : P ⊆ Q)
    {p : S} (hp : p ∈ P) (hpass : ∀ G G' : ColouredGraph D σ Pᶜ, IsPassage Q p G G' → f G = f G')
    (hd : IsEmbeddedDisc σ univ g) (hc : g squareCentre = p) (hgQ : g '' unitSquare ∩ Q = {p})
    {G G' : ColouredGraph D σ Pᶜ} (hag : G.AgreeOutside G'.toGraphData (g '' unitSquare))
    (hgen : ∀ H ∈ ({G, G'} : Set (ColouredGraph D σ Pᶜ)),
      IsTransverse H.toGraphData g (unitSquare ∩ lowerSide Complex.I (1 / 2)) ∧
      IsTransverse H.toGraphData g (unitSquare ∩ upperSide Complex.I (1 / 2)) ∧
      g ⟨0, 1 / 2⟩ ∉ H.support ∧ g ⟨1, 1 / 2⟩ ∉ H.support)
    {L : List (Leg D)} {c : 𝟙_ D ⟶ legsObj L} (hv : HasValue G.toGraphData g unitSquare L c)
    (hv' : HasValue G'.toGraphData g unitSquare L c) : f G = f G' := by
  obtain ⟨h1, h2, -, h3⟩ := hgen G (.inl rfl)
  obtain ⟨h1', h2', -, h3'⟩ := hgen G' (.inr rfl)
  obtain ⟨H, hagH, hfH, hvH, hH⟩ := exists_free hC hf hQ hPQ hp hpass hd hc hgQ G h1 h2 h3 hv
  obtain ⟨H', hagH', hfH', hvH', hH'⟩ :=
    exists_free hC hf hQ hPQ hp hpass hd hc hgQ G' h1' h2' h3' hv'
  rw [hfH, hfH', hf.eq_of_free hQ hd (by rw [hgQ, hc])
    (AgreeOutside.trans ⟨hagH.2, hagH.1⟩ (AgreeOutside.trans hag hagH')) hH hH' hvH hvH']

/-- **The kernel of filling the punctures in** is spanned by the differences of the graphs one
strand of which passes a puncture on the right and on the left. -/
theorem ker_inclusion [MonoidalPreadditive D] [MonoidalLinear k D] (hC : IsUnitCentral D)
    (hP : P.Finite) :
    LinearMap.ker (inclusion k (C := D) σ (subset_univ Pᶜ)) =
      Submodule.span k {x | ∃ (p : S) (G G' : ColouredGraph D σ Pᶜ), IsPassage P p G G' ∧
        x = netClass k σ (Finsupp.single G 1) - netClass k σ (Finsupp.single G' 1)} := by
  set N := Submodule.span k {x | ∃ (p : S) (G G' : ColouredGraph D σ Pᶜ), IsPassage P p G G' ∧
    x = netClass k σ (Finsupp.single G 1) - netClass k σ (Finsupp.single G' 1)} with hN
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rw [← N.ker_mkQ]
    refine ker_inclusion_le_ker hC hP N.mkQ fun p hp g hd hc hgP G G' hag hgen L c hv hv' =>
      eq_of_hasValue hC (isLocalIn_netClass.comp N.mkQ) hP Subset.rfl hp (fun H H' hH => ?_) hd hc
        hgP hag hgen hv hv'
    show N.mkQ (netClass k σ (Finsupp.single H 1)) = N.mkQ (netClass k σ (Finsupp.single H' 1))
    rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, N.ker_mkQ]
    exact Submodule.subset_span ⟨p, H, H', hH, rfl⟩
  · rintro _ ⟨p, G, G', ⟨h, a, hd, -, -, hag, hs, hs'⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero, inclusion_netClass,
      inclusion_netClass]
    exact netClass_eq_of_hasValue hd (hs.hasValue (X := a.1)) hs'.hasValue hag

end FurtherNotions.FilledPuncture
