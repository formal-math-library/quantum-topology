/-
An open four-manifold that holds a ball and handles with their corners.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.Function
import Canon.Lemmas.Kirby.ZeroTrace.RoundedTrace
import Canon.Lemmas.Manifold.DiscreteCopies
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Manifold.OrientedManifold

/-!
# Thickened handlebodies

For tubes of some components of a link in the 3-sphere, the open ball of radius `5/4` and one open
bidisc of radii `5/4` for each tube, glued by the collar maps, form an oriented open 4-manifold
without boundary.  The closed ball and the closed bidiscs lie in it with their corners, and the
maps of both are restrictions of local diffeomorphisms.

## Main definitions

* `Handlebody.Thickening T f`: such a manifold with the two kinds of maps.
* `Handlebody.handleBox`: the open bidisc of radii `5/4`.

## Main results

* `Handlebody.nonempty_thickening`: it exists.
-/

noncomputable section

open Set Metric Filter Function TopologicalSpace
open scoped Manifold ContDiff Topology

open Kirby

namespace HandleCalculus.Handlebody

open HandleCalculus.Presentation (handleCoords)

/-- Four-dimensional Euclidean space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The open bidisc of radii `5/4`. -/
def handleBox : Set (ℂ × ℂ) := ball 0 (5 / 4) ×ˢ ball 0 (5 / 4)

/-- The bidisc of radii `5/4` as an open set of space. -/
def handleOpens : Opens E4 :=
  ⟨handleCoords ⁻¹' handleBox, (isOpen_ball.prod isOpen_ball).preimage handleCoords.continuous⟩

/-- The ball of radius `5/4` as an open set of space. -/
def ballOpens : Opens E4 := ⟨ball 0 (5 / 4), isOpen_ball⟩

variable {n m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- An oriented open 4-manifold with local diffeomorphisms of the ball of radius `5/4` and of one
bidisc for each of the tubes, each injective, which meet as the collar maps say. -/
structure Thickening (T : Knot.Tube L) (f : Fin m ↪ Fin n) where
  /-- The manifold. -/
  space : Manifold.OrientedManifold.{0} (𝓡 4)
  /-- The map of the ball. -/
  ball : EuclideanSpace ℝ (Fin 4) → space.carrier
  /-- The maps of the handles. -/
  handle : Fin m → ℂ × ℂ → space.carrier
  isLocalDiffeomorphAt_ball : ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) (5 / 4),
    IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ ball p
  preservesAt_ball : ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) (5 / 4),
    (Manifold.Orientation.euclidean 4).PreservesAt space.orientation ball p
  isLocalDiffeomorphAt_handle : ∀ j, ∀ q ∈ handleBox,
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ (handle j) q
  injOn_ball : InjOn ball (Metric.ball 0 (5 / 4))
  handle_eq : ∀ i j, ∀ q ∈ handleBox, ∀ q' ∈ handleBox, handle i q = handle j q' → i = j ∧ q = q'
  ball_eq_handle_iff : ∀ j, ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) (5 / 4),
    ∀ q ∈ handleBox, ball p = handle j q ↔ q ∈ shell ∧ collarMap T (f j) q = p

/-- A map that undoes the inclusion of an open set is a local diffeomorphism there. -/
theorem isLocalDiffeomorphAt_of_val_eq {U : Opens E4} {r : E4 → U}
    (hr : ∀ y ∈ U, (r y : E4) = y) {x : E4} (hx : x ∈ U) :
    IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ r x := by
  obtain ⟨Φ, h1, h2⟩ := Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 4) (n := ∞) U ⟨x, hx⟩
  have h3 : x ∈ Φ.target := by
    have e : x = Φ ⟨x, hx⟩ := h2 h1
    rw [e]
    exact Φ.map_source h1
  refine ⟨Φ.symm, h3, fun y hy => Subtype.ext ?_⟩
  have h4 : Φ (Φ.symm y) = y := Φ.right_inv' hy
  have h5 : (Φ.symm y : E4) = y := (h2 (Φ.map_target hy)).trans h4
  exact (hr y (h5 ▸ (Φ.symm y).2)).trans h5.symm

open Classical in
/-- A point of the ball, with a default value. -/
def toBallOpens (p : E4) : ballOpens :=
  if h : p ∈ ballOpens then ⟨p, h⟩ else ⟨0, mem_ball_self (by norm_num)⟩

/-- On the ball the point is the given one. -/
theorem val_toBallOpens {p : E4} (h : p ∈ ballOpens) : (toBallOpens p : E4) = p := by
  rw [toBallOpens, dif_pos h]

open Classical in
/-- A point of the bidisc, with a default value. -/
def toHandleOpens (p : E4) : handleOpens :=
  if h : p ∈ handleOpens then ⟨p, h⟩ else ⟨0, by simp [handleOpens, handleBox]⟩

/-- On the bidisc the point is the given one. -/
theorem val_toHandleOpens {p : E4} (h : p ∈ handleOpens) : (toHandleOpens p : E4) = p := by
  rw [toHandleOpens, dif_pos h]

/-- The collar map as a map of space is smooth with bijective differential on the shell, and the
shell is connected, so it keeps or reverses orientation throughout. -/
theorem exists_sign_collarMap (T : Knot.Tube L) (i : Fin n) :
    ∃ b : Bool, ∀ x ∈ handleCoords ⁻¹' shell,
      (Manifold.Orientation.euclidean 4).PreservesAt
        (if b then Manifold.Orientation.euclidean 4 else -Manifold.Orientation.euclidean 4)
        (collarMap T i ∘ handleCoords) x := by
  have hsm : ∀ x ∈ handleCoords ⁻¹' shell,
      ContMDiffAt (𝓡 4) (𝓡 4) 1 (collarMap T i ∘ handleCoords) x := fun x hx =>
    (((contDiffAt_collarMap T i (ne_zero_of_mem_shell hx)).comp x
      handleCoords.contDiff.contDiffAt).contMDiffAt).of_le (by simp)
  have hbij : ∀ x ∈ handleCoords ⁻¹' shell,
      Bijective (mfderiv (𝓡 4) (𝓡 4) (collarMap T i ∘ handleCoords) x) := fun x hx => by
    have h := ((contDiffAt_collarMap T i (ne_zero_of_mem_shell hx)).differentiableAt
      (by simp)).hasFDerivAt.comp x handleCoords.hasFDerivAt
    rw [mfderiv_eq_fderiv, h.fderiv]
    exact (bijective_fderiv_collarMap T i (ne_zero_of_mem_shell hx) (by linarith [hx.2])).comp
      handleCoords.bijective
  have hpc : IsPreconnected (handleCoords ⁻¹' shell) := by
    have e : handleCoords ⁻¹' shell = handleCoords.symm '' shell :=
      (handleCoords.toEquiv.symm.image_eq_preimage_symm shell).symm
    rw [e]
    exact isPreconnected_shell.image _ handleCoords.symm.continuous.continuousOn
  have h₀ : handleCoords.symm ((1 : ℂ), (0 : ℂ)) ∈ handleCoords ⁻¹' shell := by
    rw [mem_preimage, ContinuousLinearEquiv.apply_symm_apply]
    exact mem_shell_of_norm_eq_one (by simp)
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 4)
    (Manifold.Orientation.euclidean 4) (hbij _ h₀) with h | h
  · exact ⟨true, fun x hx => h.of_isPreconnected hpc hsm hbij h₀ hx⟩
  · exact ⟨false, fun x hx => h.of_isPreconnected hpc hsm hbij h₀ hx⟩

/-- The thickening of the ball and of handles along tubes exists. -/
theorem nonempty_thickening (T : Knot.Tube L) (f : Fin m ↪ Fin n) :
    Nonempty (Thickening T f) := by
  classical
  let _ : ChartedSpace E4 (Fin (m + 1) × handleOpens) :=
    Manifold.copiesChartedSpace (Fin (m + 1)) E4 handleOpens
  have : IsManifold (𝓡 4) ∞ (Fin (m + 1) × handleOpens) := Manifold.isManifold_copies
  have : IsManifold (𝓡 4) 1 (Fin (m + 1) × handleOpens) :=
    IsManifold.of_le (n := ∞) (by simp)
  have : Nonempty (Fin (m + 1) × handleOpens) := ⟨(0, toHandleOpens 0)⟩
  -- the collars of the handles in their numbers
  let σ : Fin (m + 1) × handleOpens → ballOpens := fun x => toBallOpens
    (if h : ∃ j : Fin m, x.1 = j.castSucc then collarMap T (f h.choose) (handleCoords x.2) else 0)
  have hσ : ∀ (x : Fin (m + 1) × handleOpens) (j : Fin m), x.1 = j.castSucc →
      σ x = toBallOpens (collarMap T (f j) (handleCoords x.2)) := fun x j hj => by
    have h : ∃ j : Fin m, x.1 = j.castSucc := ⟨j, hj⟩
    have e : h.choose = j := Fin.castSucc_injective m (h.choose_spec.symm.trans hj)
    simp only [σ, dif_pos h, e]
  let U : Opens (Fin (m + 1) × handleOpens) :=
    ⟨{x | (∃ j : Fin m, x.1 = j.castSucc) ∧ handleCoords (x.2 : E4) ∈ shell},
      ((isOpen_discrete {i : Fin (m + 1) | ∃ j : Fin m, i = j.castSucc}).preimage
        continuous_fst).inter (isOpen_shell.preimage (handleCoords.continuous.comp
          (continuous_subtype_val.comp continuous_snd)))⟩
  have hmem : ∀ {q : ℂ × ℂ} (i : Fin n), q ∈ shell → collarMap T i q ∈ ballOpens :=
    fun {q} i hq => mem_ball_zero_iff.2 (by
      rw [norm_collarMap T i (by linarith [hq.2])]; linarith [hq.1])
  have hval : ∀ x ∈ U, ∀ j : Fin m, x.1 = j.castSucc →
      (σ x : E4) = collarMap T (f j) (handleCoords x.2) := fun x hx j hj => by
    rw [hσ x j hj, val_toBallOpens (hmem _ hx.2)]
  have hinj : InjOn σ U := fun x hx y hy e => by
    obtain ⟨i, hi⟩ := hx.1
    obtain ⟨j, hj⟩ := hy.1
    have e' := congrArg Subtype.val e
    rw [hval x hx i hi, hval y hy j hj] at e'
    obtain ⟨h1, h2⟩ := eq_of_collarMap_eq T hx.2 hy.2 e'
    exact Prod.ext (by rw [hi, hj, f.injective h1]) (Subtype.ext (handleCoords.injective h2))
  have hcoll : ∀ i, ∀ q ∈ shell,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ (collarMap T i) q := fun i q hq => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ ?_
    · filter_upwards [isOpen_shell.mem_nhds hq] with y hy
      exact (contDiffAt_collarMap T i (ne_zero_of_mem_shell hy)).contMDiffAt
    · rw [mfderiv_eq_fderiv]
      exact bijective_fderiv_collarMap T i (ne_zero_of_mem_shell hq) (by linarith [hq.2])
  have hld : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ σ x := fun x hx => by
    obtain ⟨j, hj⟩ := hx.1
    have h1 : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞
        (toBallOpens ∘ collarMap T (f j) ∘ handleCoords ∘ Subtype.val ∘ Prod.snd) x :=
      ((((Manifold.isLocalDiffeomorphAt_snd_copies x).comp (𝓡 4) E4
        (Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 4) handleOpens x.2)).comp 𝓘(ℝ, ℂ × ℂ)
          (ℂ × ℂ) (handleCoords.toDiffeomorph.isLocalDiffeomorph _)).comp (𝓡 4) E4
            (hcoll (f j) _ hx.2)).comp (𝓡 4) ballOpens
              (isLocalDiffeomorphAt_of_val_eq (fun y hy => val_toBallOpens hy) (hmem _ hx.2))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [((isOpen_discrete {x.1}).preimage continuous_fst).mem_nhds
      (show x.1 ∈ ({x.1} : Set (Fin (m + 1))) from rfl)] with z hz
    exact hσ z j ((show z.1 = x.1 from hz).trans hj)
  obtain ⟨D, hDU, -, hDσ, hD⟩ :=
    Manifold.OpenGluing.exists_of_isLocalDiffeomorphAt (I := 𝓡 4) (n := ∞) U σ hinj hld
  have hD1 : D.IsSmooth (𝓡 4) 1 :=
    ⟨fun x hx => (hD.1 x hx).of_le (by simp), fun y hy => (hD.2 y hy).of_le (by simp)⟩
  have : IsManifold (𝓡 4) ∞ D.Space := Manifold.OpenGluing.isManifold hD
  have : IsManifold (𝓡 4) 1 D.Space := IsManifold.of_le (n := ∞) (by simp)
  -- the space is Hausdorff: the collar leaves the ball at its inner edge
  have : T2Space D.Space := by
    refine D.t2Space fun x y hx _ => ?_
    by_cases h : ∃ j : Fin m, x.1 = j.castSucc
    · have hs : handleCoords (x.2 : E4) ∉ shell := fun hs => hx (by rw [hDU]; exact ⟨h, hs⟩)
      have hx2 : ‖(handleCoords (x.2 : E4)).1‖ < 5 / 4 := mem_ball_zero_iff.1 x.2.2.1
      have hle : ‖(handleCoords (x.2 : E4)).1‖ ≤ 3 / 4 := not_lt.1 fun h' => hs ⟨h', hx2⟩
      obtain ⟨r, hr1, hr2⟩ := exists_between (mem_ball_zero_iff.1 y.2)
      refine ⟨{z | ‖(handleCoords (z.2 : E4)).1‖ < 2 - r}, {p | ‖(p : E4)‖ < r},
        isOpen_lt (handleCoords.continuous.comp
          (continuous_subtype_val.comp continuous_snd)).fst.norm continuous_const,
        isOpen_lt continuous_subtype_val.norm continuous_const,
        (show _ < 2 - r by linarith), hr1, fun z hz hzU hzB => ?_⟩
      rw [hDU] at hzU
      obtain ⟨j, hj⟩ := hzU.1
      rw [hDσ, mem_ofPred_eq, hval z hzU j hj, norm_collarMap T _ (by linarith [hzU.2.2])] at hzB
      have hz' : ‖(handleCoords (z.2 : E4)).1‖ < 2 - r := hz
      linarith
    · refine ⟨{x.1} ×ˢ univ, univ, (isOpen_discrete _).prod isOpen_univ, isOpen_univ,
        ⟨rfl, mem_univ _⟩, mem_univ _, fun z hz hzU => ?_⟩
      rw [hDU] at hzU
      exact absurd ⟨hzU.1.choose, (show z.1 = x.1 from hz.1) ▸ hzU.1.choose_spec⟩ h
  have : SecondCountableTopology D.Space := by
    have hop : IsOpenMap D.proj := D.isLocalHomeomorph_proj.isOpenMap
    exact (hop.isQuotientMap D.continuous_proj D.surjective_proj).secondCountableTopology hop
  -- the orientation
  choose b hb using fun j : Fin m => exists_sign_collarMap T (f j)
  let oP := Manifold.Orientation.restrictOpens (Manifold.Orientation.euclidean 4) handleOpens
  let oB := Manifold.Orientation.restrictOpens (Manifold.Orientation.euclidean 4) ballOpens
  let sgn : Fin (m + 1) → Bool := Fin.lastCases true b
  obtain ⟨oA₀, hoA₀, -⟩ := Manifold.Orientation.existsUnique_preserves oP
    (f := (Prod.snd : Fin (m + 1) × handleOpens → handleOpens))
    (Manifold.contMDiff_snd_copies) fun x =>
      (Manifold.isLocalDiffeomorphAt_snd_copies (k := ∞) x).bijective_mfderiv (by simp)
  let oA := oA₀.signed ⟨fun x => sgn x.1,
    (IsLocallyConstant.of_discrete sgn).comp_continuous continuous_fst⟩
  have hσo : ∀ x ∈ D.U, oA.PreservesAt oB D.σ x := fun x hx => by
    rw [hDU] at hx
    obtain ⟨j, hj⟩ := hx.1
    rw [hDσ]
    refine Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val)
      (Manifold.Orientation.restrictOpens_preserves _ ballOpens _) ?_
      (contMDiff_subtype_val.mdifferentiableAt (n := 1) one_ne_zero)
      ((hld x hx).contMDiffAt.mdifferentiableAt (by simp))
    have hsnd : MDifferentiableAt (𝓡 4) (𝓡 4)
        (fun z : Fin (m + 1) × handleOpens => (z.2 : E4)) x :=
      ((contMDiff_subtype_val (n := ∞)).comp
        Manifold.contMDiff_snd_copies).mdifferentiableAt (by simp)
    have hc : MDifferentiableAt (𝓡 4) (𝓡 4) (collarMap T (f j) ∘ handleCoords) (x.2 : E4) :=
      (((contDiffAt_collarMap T (f j) (ne_zero_of_mem_shell hx.2)).comp (x.2 : E4)
        handleCoords.contDiff.contDiffAt).contMDiffAt).mdifferentiableAt (by simp)
    have hs0 : oA₀.PreservesAt (Manifold.Orientation.euclidean 4)
        (fun z : Fin (m + 1) × handleOpens => (z.2 : E4)) x :=
      (Manifold.Orientation.restrictOpens_preserves _ handleOpens _).comp
        (f := Prod.snd) (x := x) (hoA₀ x)
        (contMDiff_subtype_val.mdifferentiableAt (n := 1) one_ne_zero)
        (Manifold.contMDiff_snd_copies.mdifferentiableAt (n := 1) one_ne_zero)
    have hsg : sgn x.1 = b j := by rw [hj]; exact Fin.lastCases_castSucc j
    have hcomp : oA.PreservesAt (Manifold.Orientation.euclidean 4)
        ((collarMap T (f j) ∘ handleCoords) ∘
          fun z : Fin (m + 1) × handleOpens => (z.2 : E4)) x := by
      cases hbj : b j with
      | true =>
        have h := hb j _ hx.2
        rw [hbj, if_pos rfl] at h
        obtain ⟨A, hA, hAo⟩ := h.comp
          (f := fun z : Fin (m + 1) × handleOpens => (z.2 : E4)) (x := x) hs0 hc hsnd
        refine ⟨A, hA, ?_⟩
        have hx' : oA.toFun x = oA₀.toFun x := if_pos (hsg.trans hbj)
        rw [hx']
        exact hAo
      | false =>
        have h := hb j _ hx.2
        rw [hbj, if_neg Bool.false_ne_true] at h
        have h' := h.neg
        rw [Manifold.Orientation.neg_neg] at h'
        obtain ⟨A, hA, hAo⟩ := h'.comp
          (f := fun z : Fin (m + 1) × handleOpens => (z.2 : E4)) (x := x) hs0.neg hc hsnd
        refine ⟨A, hA, ?_⟩
        have hx' : oA.toFun x = (-oA₀).toFun x := if_neg (by simp [hsg.trans hbj])
        rw [hx']
        exact hAo
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [U.isOpen.mem_nhds hx, ((isOpen_discrete {x.1}).preimage
      continuous_fst).mem_nhds (show x.1 ∈ ({x.1} : Set (Fin (m + 1))) from rfl)] with z hz hz1
    exact (hval z hz j ((show z.1 = x.1 from hz1).trans hj)).symm
  obtain ⟨oS, -, hinr⟩ := Manifold.OpenGluing.exists_orientation hD1 oA oB hσo
  -- the maps
  have hbox : ∀ {q : ℂ × ℂ}, q ∈ handleBox → handleCoords.symm q ∈ handleOpens :=
    fun {q} hq => show handleCoords (handleCoords.symm q) ∈ handleBox by
      rwa [ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨{
    space := { carrier := D.Space, orientation := oS }
    ball := D.inr ∘ toBallOpens
    handle := fun j => (fun z => D.inl (j.castSucc, z)) ∘ toHandleOpens ∘ handleCoords.symm
    isLocalDiffeomorphAt_ball := fun p hp =>
      (isLocalDiffeomorphAt_of_val_eq (fun y hy => val_toBallOpens hy) hp).comp (𝓡 4) D.Space
        (Manifold.OpenGluing.isLocalDiffeomorphAt_inr hD _)
    preservesAt_ball := ?_
    isLocalDiffeomorphAt_handle := fun j q hq =>
      ((handleCoords.symm.toDiffeomorph.isLocalDiffeomorph q).comp (𝓡 4) handleOpens
        (isLocalDiffeomorphAt_of_val_eq (fun y hy => val_toHandleOpens hy) (hbox hq))).comp
          (𝓡 4) D.Space ((Manifold.isLocalDiffeomorphAt_copy j.castSucc _).comp (𝓡 4) D.Space
            (Manifold.OpenGluing.isLocalDiffeomorphAt_inl hD _))
    injOn_ball := fun p hp p' hp' e => by
      rw [← val_toBallOpens hp, D.inr_injective e, val_toBallOpens hp']
    handle_eq := fun i j q hq q' hq' e => by
      have e' := D.inl_injective e
      simp only [Prod.mk.injEq, comp_apply] at e'
      have e2 := congrArg Subtype.val e'.2
      rw [val_toHandleOpens (hbox hq), val_toHandleOpens (hbox hq')] at e2
      exact ⟨Fin.castSucc_injective m e'.1, handleCoords.symm.injective e2⟩
    ball_eq_handle_iff := fun j p hp q hq => ?_ }⟩
  · intro p hp
    have h1 : (Manifold.Orientation.euclidean 4).PreservesAt oB toBallOpens p := by
      refine Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val)
        (Manifold.Orientation.restrictOpens_preserves _ ballOpens _) ?_
        (contMDiff_subtype_val.mdifferentiableAt (n := 1) one_ne_zero)
        ((isLocalDiffeomorphAt_of_val_eq (fun y hy => val_toBallOpens hy)
          hp).contMDiffAt.mdifferentiableAt (by simp))
      refine ((Manifold.Orientation.euclidean 4).preservesAt_id p).congr_of_eventuallyEq ?_
      filter_upwards [ballOpens.isOpen.mem_nhds hp] with y hy
      exact (val_toBallOpens hy).symm
    exact (hinr _).comp h1
      ((Manifold.OpenGluing.isLocalDiffeomorphAt_inr hD _).contMDiffAt.mdifferentiableAt (by simp))
      ((isLocalDiffeomorphAt_of_val_eq (fun y hy => val_toBallOpens hy)
        hp).contMDiffAt.mdifferentiableAt (by simp))
  · show D.inr (toBallOpens p) = D.inl (j.castSucc, toHandleOpens (handleCoords.symm q)) ↔ _
    have hv : handleCoords (toHandleOpens (handleCoords.symm q) : E4) = q := by
      rw [val_toHandleOpens (hbox hq), ContinuousLinearEquiv.apply_symm_apply]
    rw [eq_comm, D.inl_eq_inr_iff, hDU, hDσ]
    constructor
    · rintro ⟨hx, e⟩
      have hs : q ∈ shell := hv ▸ hx.2
      have e' := congrArg Subtype.val e
      rw [hval _ hx j rfl, val_toBallOpens hp, hv] at e'
      exact ⟨hs, e'⟩
    · rintro ⟨hs, e⟩
      refine ⟨⟨⟨j, rfl⟩, hv.symm ▸ hs⟩, Subtype.ext ?_⟩
      rw [hval _ ⟨⟨j, rfl⟩, hv.symm ▸ hs⟩ j rfl, val_toBallOpens hp, hv, e]

end HandleCalculus.Handlebody

end
