/-
Lifts of bifold bundles over subsets of one chart.
-/
import Mathlib.Analysis.Convex.Contractible
import Canon.Lemmas.GaugeAnalysis.Marking.Gluing
import Canon.Lemmas.InstantonFloer.Webs.FlatModel
import Canon.Lemmas.FurtherTheorems.DottedFoams.BallCover

/-!
# Lifts in one chart

On an open set of regular points on which a chart is injective all bundles are trivial.  So over
convex subsets isomorphisms of lifts extend.  Two open subsets that meet in two parts carry a lift
with a sign on one of the parts, which is not isomorphic to the lift in one piece.

## Main definition

* `GaugeAnalysis.WebDoors.signLift`: the lift with a sign.

## Main results

* `GaugeAnalysis.WebDoors.isCompatible_sides`: isomorphisms extend to both sides of a wall.
* `GaugeAnalysis.WebDoors.not_isCompatible_signLift`: the sign matters.
* `GaugeAnalysis.WebDoors.isCompatible_or`: of three lifts over an annulus two are isomorphic.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter TopologicalSpace InstantonWeb InstantonWeb.FlatModel
open GaugeAnalysis.BifoldConnection GaugeAnalysis.Marking
open FarTopology.Excision.CircleModel (eq_or_neg_of_lifts)
open FurtherTheorems.DottedFoams

noncomputable section

namespace GaugeAnalysis.WebDoors

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P Q : BifoldBundle A} {O : Opens M}
  (a : Patch A O) {D : Set (Coord n)} {R R' R'' T : Set M}

/-! ### Subsets of a patch -/

/-- Open subsets of a patch have open images. -/
theorem isOpen_image (hD : IsOpen D) (h : D ⊆ a.dom) : IsOpen (A.chart a.index '' D) :=
  A.isOpen_image _ _ hD fun x hx => (a.mem_dom x (h hx)).1.1

/-- An open subset of a patch is embedded. -/
theorem isOpenEmbedding_chart (hD : IsOpen D) (h : D ⊆ a.dom) :
    Topology.IsOpenEmbedding fun x : D => A.chart a.index x :=
  .of_continuous_injective_isOpenMap
    (((A.continuousOn_chart _).mono fun x hx => (a.mem_dom x (h hx)).1.1).domRestrict)
    (fun x y e => Subtype.ext (a.injOn_chart (h x.2) (h y.2) e)) fun V hV => by
      rw [← image_image (A.chart a.index) Subtype.val V]
      exact isOpen_image a (hD.isOpenMap_subtype_val V hV) (by
        rintro _ ⟨x, -, rfl⟩
        exact h x.2)

/-- Star-shaped open subsets of a patch have simply connected images. -/
theorem simplyConnectedSpace_image (hD : IsOpen D) (h : D ⊆ a.dom) {x : Coord n}
    (hs : StarConvex ℝ x D) (hx : x ∈ D) : SimplyConnectedSpace ↥(A.chart a.index '' D) := by
  have := hs.contractibleSpace ⟨x, hx⟩
  rw [image_eq_range]
  exact (isOpenEmbedding_chart a hD h).toIsEmbedding.toHomeomorph.symm.toHomotopyEquiv
    |>.simplyConnectedSpace

/-- Open subsets of a patch have locally path connected images. -/
theorem locallyPathConnectedSpace_image (hD : IsOpen D) (h : D ⊆ a.dom) :
    LocallyPathConnectedSpace ↥(A.chart a.index '' D) := by
  have := hD.locallyPathConnectedSpace
  rw [image_eq_range]
  exact (isOpenEmbedding_chart a hD h).toIsEmbedding.toHomeomorph.symm.isOpenEmbedding
    |>.locallyPathConnectedSpace

section Extension

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] {τ : FrameZeroForm A} {L : SpinLift P R}
  {L' : SpinLift Q R'}

/-- Isomorphisms of lifts extend over convex subsets of a patch. -/
theorem isCompatible_union_convex (hτ : P.IsBundleIso Q τ) (hT : IsOpen T) (hD : IsOpen D)
    (h : D ⊆ a.dom) (hc : Convex ℝ D) (hTD : Disjoint T (A.chart a.index '' D))
    (hR : T ∪ A.chart a.index '' D ⊆ R) (hR' : T ∪ A.chart a.index '' D ⊆ R')
    (hL : L.IsCompatible L' T τ) : L.IsCompatible L' (T ∪ A.chart a.index '' D) τ := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simpa using hL
  have := simplyConnectedSpace_image a hD h (hc hx) hx
  have := locallyPathConnectedSpace_image a hD h
  refine isCompatible_union_of_simplyConnected hτ hT (isOpen_image a hD h) hR hR' ?_ hL
  rw [hTD.inter_eq]
  exact isPreconnected_empty

/-- Isomorphisms of lifts extend over the two sides of a wall in a convex patch. -/
theorem isCompatible_sides (hτ : P.IsBundleIso Q τ) (hT : IsOpen T) (hc : Convex ℝ a.dom)
    (k : Fin n) (c : ℝ) (hTD : Disjoint T (A.chart a.index '' a.dom))
    (hR : T ∪ A.chart a.index '' {x ∈ a.dom | x k ≠ c} ⊆ R)
    (hR' : T ∪ A.chart a.index '' {x ∈ a.dom | x k ≠ c} ⊆ R') (hL : L.IsCompatible L' T τ) :
    L.IsCompatible L' (T ∪ A.chart a.index '' {x ∈ a.dom | x k ≠ c}) τ := by
  have hk : Continuous fun x : Coord n => x k := PiLp.continuous_apply 2 _ k
  have e : {x ∈ a.dom | x k ≠ c} = {x ∈ a.dom | x k < c} ∪ {x ∈ a.dom | c < x k} := by
    ext x
    simp only [mem_ofPred_eq, mem_union, ← and_or_left, lt_or_lt_iff_ne]
  have h1 : Convex ℝ {x ∈ a.dom | x k < c} := hc.inter ((convex_Iio c).linear_preimage
    (EuclideanSpace.proj k : Coord n →L[ℝ] ℝ).toLinearMap)
  have h2 : Convex ℝ {x ∈ a.dom | c < x k} := hc.inter ((convex_Ioi c).linear_preimage
    (EuclideanSpace.proj k : Coord n →L[ℝ] ℝ).toLinearMap)
  have o1 : IsOpen {x ∈ a.dom | x k < c} := a.isOpen_dom.inter (isOpen_lt hk continuous_const)
  have o2 : IsOpen {x ∈ a.dom | c < x k} := a.isOpen_dom.inter (isOpen_lt continuous_const hk)
  rw [e, image_union, ← union_assoc] at hR hR' ⊢
  refine isCompatible_union_convex a hτ (hT.union (isOpen_image a o1 fun x hx => hx.1)) o2
    (fun x hx => hx.1) h2 (disjoint_union_left.2 ⟨hTD.mono_right (image_mono fun x hx => hx.1), ?_⟩)
    hR hR' (isCompatible_union_convex a hτ hT o1 (fun x hx => hx.1) h1
      (hTD.mono_right (image_mono fun x hx => hx.1)) (subset_union_left.trans hR)
      (subset_union_left.trans hR') hL)
  refine disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
  obtain rfl := a.injOn_chart hy.1 hx.1 e
  exact lt_asymm hx.2 hy.2

end Extension

/-! ### Lifts with a sign -/

open Classical in
/-- The lift over two open subsets of a patch whose change of frames between the two is a sign. -/
def signLift (P : BifoldBundle A) {V : Bool → Set (Coord n)} {f : Coord n → ℝ}
    (hV : ∀ b, IsOpen (V b) ∧ V b ⊆ a.dom) (hf : ∀ x ∈ V true ∩ V false, f x = 1 ∨ f x = -1)
    (hc : ContinuousOn f (V true ∩ V false)) (hR : A.chart a.index '' (V true ∪ V false) = R) :
    SpinLift P R where
  pieces := range fun b => (a.index, V b)
  isOpen_piece := by
    rintro _ ⟨b, rfl⟩
    refine ⟨(hV b).1, fun x hx => ⟨(a.mem_dom x ((hV b).2 hx)).1, hR ▸ ⟨x, ?_, rfl⟩⟩⟩
    cases b
    exacts [Or.inr hx, Or.inl hx]
  exists_piece := by
    rintro m hm
    rw [← hR] at hm
    obtain ⟨x, hx | hx, rfl⟩ := hm
    exacts [⟨_, ⟨true, rfl⟩, x, hx, rfl⟩, ⟨_, ⟨false, rfl⟩, x, hx, rfl⟩]
  lift p q x _ := if p = q then 1 else (f x : ℍ[ℝ])
  liftsRotation := by
    rintro _ ⟨b, rfl⟩ _ ⟨b', rfl⟩ x hx y hy e
    obtain rfl := a.injOn_chart ((hV b).2 hx) ((hV b').2 hy) e
    rw [P.transition_self _ _ (a.mem_dom x ((hV b).2 hx)).1]
    split_ifs with h
    · exact liftsRotation_one
    have hx' : x ∈ V true ∩ V false := by
      cases b <;> cases b' <;> first | exact absurd rfl h | exact ⟨hx, hy⟩ | exact ⟨hy, hx⟩
    rcases hf x hx' with h | h <;> rw [h]
    · simpa using liftsRotation_one
    · simpa using liftsRotation_neg_one
  lift_comp := by
    rintro _ ⟨b, rfl⟩ _ ⟨b', rfl⟩ _ ⟨b'', rfl⟩ x hx y hy z hz e e'
    obtain rfl := a.injOn_chart ((hV b).2 hx) ((hV b').2 hy) e
    by_cases h : V true = V false
    · have : ∀ b, V b = V true := fun b => by cases b; exacts [h.symm, rfl]
      simp [this]
    have h2 : x ∈ V true → x ∈ V false → (f x : ℍ[ℝ]) * f x = 1 := fun h h' => by
      rcases hf x ⟨h, h'⟩ with e | e <;> simp [e]
    cases b <;> cases b' <;> cases b'' <;> simp_all [Ne.symm h]
  continuousOn_lift := by
    rintro _ ⟨b, rfl⟩ _ ⟨b', rfl⟩ U ψ hψ
    split_ifs with h
    · exact continuousOn_const
    refine Quaternion.continuous_coe.comp_continuousOn (hc.mono fun x hx => ?_)
    have e := a.injOn_chart ((hV b').2 hx.2) ((hV b).2 hx.1.2) (hψ.2.2.2.2 x hx.1.1)
    have hx1 := hx.1.2
    have hx2 := hx.2
    simp only [e] at hx1 hx2
    cases b <;> cases b' <;> first | exact absurd rfl h | exact ⟨hx1, hx2⟩ | exact ⟨hx2, hx1⟩

/-- **The sign matters.**  Over two connected sets that meet in points of both signs, the lift with
the sign is not isomorphic to a lift in one piece. -/
theorem not_isCompatible_signLift {V : Bool → Set (Coord n)} {f : Coord n → ℝ}
    (hV : ∀ b, IsOpen (V b) ∧ V b ⊆ a.dom) (hf : ∀ x ∈ V true ∩ V false, f x = 1 ∨ f x = -1)
    (hc : ContinuousOn f (V true ∩ V false)) (hR : A.chart a.index '' (V true ∪ V false) = R)
    (hp : ∀ b, IsPreconnected (V b)) (hne : V true ≠ V false) {x y : Coord n}
    (hx : x ∈ V true ∩ V false) (hy : y ∈ V true ∩ V false) (hfx : f x = 1) (hfy : f y = -1)
    (L : SpinLift P R') (hL : (a.index, a.dom) ∈ L.pieces) :
    ¬ L.IsCompatible (signLift a P hV hf hc hR) R fun _ _ => 1 := by
  rintro ⟨u, h1, h2, h3⟩
  set K := signLift a P hV hf hc hR with hK
  have hm : ∀ b, (a.index, V b) ∈ K.pieces := fun b => ⟨b, rfl⟩
  have hVR : ∀ b, ∀ x ∈ V b, A.chart a.index x ∈ R := fun b x hx => hR ▸ ⟨x, by
    cases b
    exacts [Or.inr hx, Or.inl hx], rfl⟩
  let g : Bool → Coord n → ℝ := fun b x => (u (a.index, a.dom) (a.index, V b) x x).re
  have hg : ∀ b, ∀ x ∈ V b, u (a.index, a.dom) (a.index, V b) x x = g b x ∧
      (g b x = 1 ∨ g b x = -1) := fun b x hx => by
    have h := h1 _ hL _ (hm b) x ((hV b).2 hx) x hx rfl (hVR b x hx)
    rw [P.transition_self _ _ (a.mem_dom x ((hV b).2 hx)).1, one_mul] at h
    rcases eq_or_neg_of_lifts h liftsRotation_one with e | e <;> simp [g, e]
  have hconst : ∀ b, ∀ x ∈ V b, ∀ y ∈ V b, g b x = g b y := fun b x hx y hy =>
    sign_eq_of_isPreconnected (hp b) (Quaternion.continuous_re.comp_continuousOn
      ((h3 _ hL _ (hm b) a.dom id ⟨a.isOpen_dom, fun x hx => (a.mem_dom x hx).1.1,
        fun x hx => (a.mem_dom x hx).1.1, contDiffOn_id, fun _ _ => rfl⟩).mono fun z hz =>
          ⟨⟨(hV b).2 hz, (hV b).2 hz⟩, hz, hVR b z hz⟩)) (fun z hz => (hg b z hz).2) hx hy
  have key : ∀ z ∈ V true ∩ V false, g false z = f z * g true z := fun z hz => by
    have h := h2 _ hL _ hL _ (hm true) _ (hm false) z ((hV _).2 hz.1) z ((hV _).2 hz.1) z hz.1 z
      hz.2 rfl rfl rfl (hVR _ z hz.1)
    have e : K.lift (a.index, V true) (a.index, V false) z z = f z := if_neg fun e =>
      hne (congrArg Prod.snd e)
    rw [lift_self L hL ((hV _).2 hz.1), mul_one, e, (hg _ z hz.1).1, (hg _ z hz.2).1] at h
    simpa using congrArg (fun q : ℍ[ℝ] => q.re) h
  have k1 := key x hx
  have k2 := key y hy
  rw [hfx, hconst false x hx.2 y hy.2, hconst true x hx.1 y hy.1] at k1
  rw [hfy] at k2
  rcases (hg true y hy.1).2 with e | e <;> rw [e] at k1 k2 <;> linarith

/-- **At most two lifts over an annulus** in a patch: of three lifts two are isomorphic. -/
theorem isCompatible_or [FiniteDimensional ℝ E] [IsManifold I ∞ M] (K : SlitCover D)
    (hD : IsOpen D) (h : D ⊆ a.dom) (L : SpinLift P R) (L' : SpinLift P R') (L'' : SpinLift P R'')
    (hR : A.chart a.index '' D ⊆ R) (hR' : A.chart a.index '' D ⊆ R')
    (hR'' : A.chart a.index '' D ⊆ R'') :
    (L.IsCompatible L' (A.chart a.index '' D) fun _ _ => 1) ∨
      (L'.IsCompatible L'' (A.chart a.index '' D) fun _ _ => 1) ∨
        L.IsCompatible L'' (A.chart a.index '' D) fun _ _ => 1 := by
  rw [image_eq_range] at hR hR' hR'' ⊢
  have he := isOpenEmbedding_chart a hD h
  let W : Opens M := ⟨range fun x : D => A.chart a.index x, he.isOpen_range⟩
  have hW : Disjoint (W : Set M) S := (disjoint_singular L).mono_left hR
  obtain ⟨L₁, -, -, h1⟩ := exists_innerLift L W.isOpen hR
  obtain ⟨L₂, -, -, h2⟩ := exists_innerLift L' W.isOpen hR'
  obtain ⟨L₃, -, -, h3⟩ := exists_innerLift L'' W.isOpen hR''
  let φ : W ≃ₜ D := he.toIsEmbedding.toHomeomorph.symm
  have hφ : Topology.IsEmbedding fun m : W => (φ m : Coord n) :=
    Topology.IsEmbedding.subtypeVal.comp φ.isEmbedding
  have K' : SlitCover (((↑) : W → M) ⁻¹' (W : Set M)) := K.preimage hφ
    (fun x hx => ⟨φ.symm ⟨x, hx⟩, by simp⟩) (by ext m; simp)
  have key : ∀ {J J' : SpinLift P (W : Set M)}, ((openLift hW J).IsCompatible (openLift hW J')
      (((↑) : W → M) ⁻¹' (W : Set M)) fun _ _ => 1) → J.IsCompatible J' (W : Set M) fun _ _ => 1 :=
    fun {J J'} hJ => by
      simpa using (isCompatible_openLift_iff (hO := hW) (T := (W : Set M)) (τ := fun _ _ => 1)).1 hJ
  have hc : ∀ {U U' : Set M} {J : SpinLift P U} {J' : SpinLift P U'}
      {J₁ J₂ : SpinLift P (W : Set M)}, (J.IsCompatible J₁ W fun _ _ => 1) → (J'.IsCompatible J₂ W fun _ _ => 1) →
        (J₁.IsCompatible J₂ W fun _ _ => 1) → J.IsCompatible J' W fun _ _ => 1 :=
    fun k1 k2 k3 => isCompatible_one_trans subset_rfl k1
      (isCompatible_one_trans subset_rfl k3 (isCompatible_one_symm k2))
  exact (K'.isCompatible_or (openLift hW L₁) (openLift hW L₂) (openLift hW L₃)).imp
    (fun k => hc h1 h2 (key k)) (Or.imp (fun k => hc h2 h3 (key k)) fun k => hc h1 h3 (key k))

end GaugeAnalysis.WebDoors

end
