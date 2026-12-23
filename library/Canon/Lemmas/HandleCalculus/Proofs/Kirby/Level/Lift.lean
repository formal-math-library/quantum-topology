/-
Cores of tubes in a glued manifold read in space.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.CoreBand
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.SpatialMoves
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Tubes
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.Coordinates
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.JoinBands
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Slide.Detour.Clear

/-!
# Cores of tubes read in space

A manifold glued from a link in space has space less the link as an open set.  Tubes whose cores
lie there give a framed link in space, and with the dots on the surgery link a diagram; moving
them inside this set keeps the diagram up to isotopy.

## Main definitions

* `HandleCalculus.spaceLift`: the coordinates of this open set.
* `HandleCalculus.IsReadable`, `HandleCalculus.readLink`, `HandleCalculus.readPair`: the link read.
* `HandleCalculus.AreReadRelated`: the diagrams read are related by moves.

## Main results

* `HandleCalculus.areReadRelated_of_family`
* `HandleCalculus.readLink_eq_of_band`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology
open Canon (SpatialFramedLink ClosedOrientedManifold SphereThree toSphereThree)

namespace HandleCalculus

open Cerf

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {Y : ClosedOrientedManifold 3} {F : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → Y.carrier}
  {σ : Fin F.numComponents → ℝ × ℂ → Y.carrier} {m : ℕ}

/-- The coordinates of space on the image of space less the link. -/
def spaceLift (F : SpatialFramedLink) (ψ : SphereThree → Y.carrier) : Y.carrier → E3 :=
  invFunOn (ψ ∘ toSphereThree) F.toLink.imageᶜ

/-- The image of space less the link is open. -/
theorem isOpen_exteriorImage (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ) :
    IsOpen (exteriorImage F ψ) :=
  (Detour.isOpen_exterior g).1

/-- The coordinates of an image point. -/
theorem spaceLift_apply (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ) {x : E3}
    (hx : x ∉ F.toLink.image) : spaceLift F ψ (ψ (toSphereThree x)) = x :=
  (injOn_gluing g).leftInvOn_invFunOn hx

/-- The coordinates lie off the link and give the point back. -/
theorem spaceLift_mem {y : Y.carrier} (hy : y ∈ exteriorImage F ψ) :
    spaceLift F ψ y ∉ F.toLink.image ∧ ψ (toSphereThree (spaceLift F ψ y)) = y :=
  ⟨invFunOn_mem hy, invFunOn_eq (f := ψ ∘ toSphereThree) hy⟩

/-- The coordinates are smooth. -/
theorem contMDiffAt_spaceLift (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ) {y : Y.carrier}
    (hy : y ∈ exteriorImage F ψ) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (spaceLift F ψ) y := by
  obtain ⟨x, hx, rfl⟩ := hy
  have hloc := isLocalDiffeomorphAt_gluing g hx
  have hinv : hloc.localInverse ((ψ ∘ toSphereThree) x) = x :=
    hloc.localInverse_left_inv hloc.localInverse_mem_target
  refine hloc.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source,
    hloc.localInverse_contMDiffAt.continuousAt.preimage_mem_nhds
      (hinv.symm ▸ (isOpen_compl_iff.2 (show IsClosed F.toLink.image from
        isClosed_iUnion_of_finite fun i => ((F.periodic i).compact_of_continuous one_ne_zero
          (F.smooth i).continuous).isClosed)).mem_nhds hx)] with z hz hzo
  conv_lhs => rw [← hloc.localInverse_right_inv hz]
  exact spaceLift_apply g hzo

/-- The cores of the tubes are embedded and lie over space less the link. -/
structure IsReadable (F : SpatialFramedLink) (ψ : SphereThree → Y.carrier)
    (T : Fin m → ℝ × ℂ → Y.carrier) : Prop where
  /-- The cores are embedded. -/
  cores : IsCores T
  /-- They lie over space less the link. -/
  mem : ∀ i s, T i (s, 0) ∈ exteriorImage F ψ

variable {T : Fin m → ℝ × ℂ → Y.carrier}

/-- A tube in the coordinates is smooth near a point over space less the link. -/
theorem contDiffAt_spaceLift_comp (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → Y.carrier} {p : E}
    (hf : ContMDiffAt 𝓘(ℝ, E) (𝓡 3) ∞ f p) (hp : f p ∈ exteriorImage F ψ) :
    ContDiffAt ℝ ∞ (spaceLift F ψ ∘ f) p :=
  contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_spaceLift g hp).comp p hf)

/-- A family of tubes smooth for the product of the models is smooth for the model of the
product. -/
theorem contMDiff_modelTriple {f : ℝ × ℝ × ℂ → Y.carrier}
    (h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞ f) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℂ) (𝓡 3) ∞ f :=
  h.comp ((contDiff_fst.contMDiff).prodMk ((contDiff_fst.comp contDiff_snd).contMDiff.prodMk
    (contDiff_snd.comp contDiff_snd).contMDiff))

variable (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ) (h : IsReadable F ψ T)
include g h

/-- The tube in the coordinates is differentiable at its core, injectively, and the gluing gives
back its framed core. -/
theorem spaceLift_comp_core (i : Fin m) (s : ℝ) :
    ContDiffAt ℝ ∞ (spaceLift F ψ ∘ T i) (s, 0) ∧
      Injective (fderiv ℝ (spaceLift F ψ ∘ T i) (s, 0)) ∧
      ∀ v, tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)
        (⟨spaceLift F ψ (T i (s, 0)), fderiv ℝ (spaceLift F ψ ∘ T i) (s, 0) v⟩ :
          TangentBundle (𝓡 3) E3) =
        (⟨T i (s, 0), mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (s, 0) v⟩ :
          TangentBundle (𝓡 3) Y.carrier) := by
  have hT := h.cores.contMDiff i
  have hc : ContDiffAt ℝ ∞ (spaceLift F ψ ∘ T i) (s, 0) :=
    contDiffAt_spaceLift_comp g (contMDiff_modelProd hT _) (h.mem i s)
  obtain ⟨hoff, hback⟩ := spaceLift_mem (h.mem i s)
  have hev : (fun p => (ψ ∘ toSphereThree) ((spaceLift F ψ ∘ T i) p)) =ᶠ[𝓝 (s, (0 : ℂ))] T i := by
    filter_upwards [(isOpen_exteriorImage g).preimage hT.continuous |>.mem_nhds (h.mem i s)]
      with p hp
    exact (spaceLift_mem hp).2
  have hd : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (spaceLift F ψ ∘ T i) (s, 0) :=
    ((contMDiffAt_spaceLift g (h.mem i s)).comp (s, 0) (hT _)).mdifferentiableAt (by simp)
  have hfd : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (spaceLift F ψ ∘ T i) (s, 0) =
      fderiv ℝ (spaceLift F ψ ∘ T i) (s, 0) := by
    rw [← mfderiv_eq_fderiv, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  have hχ := ((isLocalDiffeomorphAt_gluing g hoff).mdifferentiableAt (by simp))
  have hcomp : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (s, 0) =
      (mfderiv (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) ((spaceLift F ψ ∘ T i) (s, 0))).comp
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (spaceLift F ψ ∘ T i) (s, 0)) :=
    hev.mfderiv_eq.symm.trans (mfderiv_comp (s, 0) hχ hd)
  rw [hfd] at hcomp
  refine ⟨hc, fun v w e => (h.cores.mfderiv_bijective i s).1 ?_, fun v => ?_⟩
  · rw [hcomp]
    exact congrArg (mfderiv (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) _) e
  · refine Bundle.TotalSpace.ext hback (heq_of_eq ?_)
    rw [hcomp]
    rfl

/-- The framed link read off the cores, numbered as the tubes. -/
def readLink : SpatialFramedLink where
  numComponents := m
  curve i t := spaceLift F ψ (T i (2 * Real.pi * t, 0))
  smooth i := contDiff_iff_contDiffAt.2 fun t =>
    show ContDiffAt ℝ ∞ ((spaceLift F ψ ∘ T i) ∘ fun t : ℝ => (2 * Real.pi * t, (0 : ℂ))) t from
      (spaceLift_comp_core g h i _).1.comp t (by fun_prop)
  periodic i t := by
    show spaceLift F ψ (T i (2 * Real.pi * (t + 1), 0)) = spaceLift F ψ (T i (2 * Real.pi * t, 0))
    rw [mul_add, mul_one, h.cores.periodic]
  deriv_ne_zero i t := by
    have hd := ((spaceLift_comp_core g h i (2 * Real.pi * t)).1.differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t
        (((hasDerivAt_id' t).const_mul (2 * Real.pi)).prodMk (hasDerivAt_const t (0 : ℂ)))
    rw [show (fun t => spaceLift F ψ (T i (2 * Real.pi * t, 0))) =
      (spaceLift F ψ ∘ T i) ∘ fun t => (2 * Real.pi * t, (0 : ℂ)) from rfl, hd.deriv]
    exact (map_ne_zero_iff _ (spaceLift_comp_core g h i _).2.1).2 (by simp [Real.pi_ne_zero])
  eq_imp i j s t e := by
    have e' := congrArg (fun x => ψ (toSphereThree x)) e
    simp only [(spaceLift_mem (h.mem i _)).2, (spaceLift_mem (h.mem j _)).2] at e'
    obtain ⟨hij, n, hn⟩ := h.cores.injective i j _ _ e'
    refine ⟨hij, -n, ?_⟩
    have : (s - t) * (2 * Real.pi) = n * (2 * Real.pi) := by linarith
    have := mul_right_cancel₀ Real.two_pi_pos.ne' this
    push_cast
    linarith
  framing i t := fderiv ℝ (spaceLift F ψ ∘ T i) (2 * Real.pi * t, 0) ((0 : ℝ), (1 : ℂ))
  isFraming i := by
    refine ⟨contDiff_iff_contDiffAt.2 fun t => ?_, fun t => ?_, fun t c e => ?_⟩
    · exact ((((spaceLift_comp_core g h i (2 * Real.pi * t)).1.fderiv_right (m := ∞)
        (by simp)).comp t (f := fun t : ℝ => ((2 * Real.pi * t, 0) : ℝ × ℂ))
          (by fun_prop)).clm_apply contDiffAt_const)
    · show fderiv ℝ (spaceLift F ψ ∘ T i) (2 * Real.pi * (t + 1), 0) _ =
        fderiv ℝ (spaceLift F ψ ∘ T i) (2 * Real.pi * t, 0) _
      have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := spaceLift F ψ ∘ T i)
        (x := ((2 * Real.pi * t, 0) : ℝ × ℂ)) ((2 * Real.pi, 0) : ℝ × ℂ)
      rw [show (fun x : ℝ × ℂ => (spaceLift F ψ ∘ T i) (x + (2 * Real.pi, 0))) =
        spaceLift F ψ ∘ T i from funext fun x => by
          simp only [comp_apply]
          rw [show x + (2 * Real.pi, (0 : ℂ)) = (x.1 + 2 * Real.pi, x.2) from
            Prod.ext rfl (add_zero _), h.cores.periodic]] at h1
      rw [h1]
      simp [mul_add]
    · have hd := ((spaceLift_comp_core g h i (2 * Real.pi * t)).1.differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt t
          (((hasDerivAt_id' t).const_mul (2 * Real.pi)).prodMk (hasDerivAt_const t (0 : ℂ)))
      rw [show (fun t => spaceLift F ψ (T i (2 * Real.pi * t, 0))) =
        (spaceLift F ψ ∘ T i) ∘ fun t => (2 * Real.pi * t, (0 : ℂ)) from rfl, hd.deriv,
        ← map_smul] at e
      simpa using congrArg Prod.snd ((spaceLift_comp_core g h i _).2.1 e)

/-- The gluing carries the framed link read to the framed cores. -/
theorem tangentMap_readLink (i : Fin m) (t : ℝ) :
    tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) ((readLink g h).toFramedLink.band i t) =
      coreBand T i t :=
  (spaceLift_comp_core g h i (2 * Real.pi * t)).2.2 _

/-- The link read avoids the surgery link. -/
theorem isApart_readLink : F.IsApart (readLink g h) := fun a i s t e =>
  (spaceLift_mem (h.mem i (2 * Real.pi * t))).1 (mem_iUnion.2 ⟨a, s, e⟩)

/-- The surgery link with the link read. -/
def readPair : SpatialFramedLink := F.join (readLink g h) (isApart_readLink g h)

/-- Loops with the framed cores as their images are the link read. -/
theorem readLink_eq_of_band {G : SpatialFramedLink} (e : Fin m ≃ Fin G.numComponents)
    (hG : Disjoint G.toFramedLink.image F.toFramedLink.image)
    (hb : ∀ i t, tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (G.toFramedLink.band (e i) t) =
      coreBand T i t) (i : Fin m) :
    G.curve (e i) = (readLink g h).curve i ∧ G.framing (e i) = (readLink g h).framing i := by
  have key : ∀ t, G.curve (e i) t = (readLink g h).curve i t ∧
      G.framing (e i) t = (readLink g h).framing i t := fun t => by
    have hx : G.curve (e i) t ∉ F.toLink.image := fun hm => disjoint_left.1 hG
      (G.toFramedLink.proj_band_mem_image (e i) t) ((image_toFramedLink F).symm ▸ hm)
    have h1 := hb i t
    have hp : G.curve (e i) t = (readLink g h).curve i t := by
      refine injOn_gluing g hx (spaceLift_mem (h.mem i _)).1 ?_
      exact (congrArg Bundle.TotalSpace.proj h1).trans (spaceLift_mem (h.mem i _)).2.symm
    have h2 : tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)
        (⟨G.curve (e i) t, G.framing (e i) t⟩ : TangentBundle (𝓡 3) E3) =
      tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)
        (⟨G.curve (e i) t, (readLink g h).framing i t⟩ : TangentBundle (𝓡 3) E3) :=
      h1.trans ((tangentMap_readLink g h i t).symm.trans (congrArg _
        (Bundle.TotalSpace.ext hp.symm HEq.rfl)))
    exact ⟨hp, ((isLocalDiffeomorphAt_gluing g hx).mfderivToContinuousLinearEquiv
      (by simp)).injective (eq_of_heq (Bundle.TotalSpace.mk.inj h2).2)⟩
  exact ⟨funext fun t => (key t).1, funext fun t => (key t).2⟩

omit h

/-- The diagrams read off the two systems, with the dots on the surgery link, are related by
moves whenever both are readable. -/
def AreReadRelated (T T' : Fin m → ℝ × ℂ → Y.carrier) : Prop :=
  ∀ (h : IsReadable F ψ T) (h' : IsReadable F ψ T'),
    AreMoveRelated (readPair g h) (pairDots (isApart_readLink g h)) (readPair g h')
      (pairDots (isApart_readLink g h'))

/-- A system is related to itself. -/
theorem AreReadRelated.refl (T : Fin m → ℝ × ℂ → Y.carrier) : AreReadRelated g T T :=
  fun _ _ => AreMoveRelated.refl _ _

/-- The relation is symmetric. -/
theorem AreReadRelated.symm {T T' : Fin m → ℝ × ℂ → Y.carrier} (h : AreReadRelated g T T') :
    AreReadRelated g T' T :=
  fun a b => (h b a).symm

/-- The relation is transitive through a readable system. -/
theorem AreReadRelated.trans {T T' T'' : Fin m → ℝ × ℂ → Y.carrier} (h : AreReadRelated g T T')
    (hm : IsReadable F ψ T') (h' : AreReadRelated g T' T'') : AreReadRelated g T T'' :=
  fun a b => (h a hm).trans (h' hm b)

/-- **Moving the cores over space less the link** keeps the diagram up to isotopy. -/
theorem areReadRelated_of_family {H : ℝ → Fin m → ℝ × ℂ → Y.carrier}
    (hH : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℂ => H q.1 i q.2) (hr : ∀ u, IsReadable F ψ (H u)) :
    AreReadRelated g (H 0) (H 1) := fun h0 h1 => by
  have hK : ∀ i u s, ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℂ => spaceLift F ψ (H q.1 i q.2)) (u, s, 0) :=
    fun i u s => contDiffAt_spaceLift_comp g (contMDiff_modelTriple (hH i) _) ((hr u).mem i s)
  have hline : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((p.1, 2 * Real.pi * p.2, 0) : ℝ × ℝ × ℂ) := by
    fun_prop
  have hc : ∀ i : Fin m, ContDiff ℝ ∞ (uncurry fun u t => (readLink g (hr u)).curve i t) := fun i =>
    contDiff_iff_contDiffAt.2 fun p => (show ContDiffAt ℝ ∞
      ((fun q : ℝ × ℝ × ℂ => spaceLift F ψ (H q.1 i q.2)) ∘
        fun p : ℝ × ℝ => ((p.1, 2 * Real.pi * p.2, 0) : ℝ × ℝ × ℂ)) p from
      (hK i p.1 (2 * Real.pi * p.2)).comp p hline.contDiffAt)
  have hv : ∀ i : Fin m, ContDiff ℝ ∞ (uncurry fun u t => (readLink g (hr u)).framing i t) := fun i => by
    refine contDiff_iff_contDiffAt.2 fun p => ?_
    have hD := (((hK i p.1 (2 * Real.pi * p.2)).fderiv_right (m := ∞) (by simp)).comp p
      hline.contDiffAt).clm_apply (contDiffAt_const (c := ((0 : ℝ), (0 : ℝ), (1 : ℂ))))
    refine hD.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
    show fderiv ℝ (spaceLift F ψ ∘ H q.1 i) (2 * Real.pi * q.2, 0) ((0 : ℝ), (1 : ℂ)) =
      fderiv ℝ (fun y : ℝ × ℝ × ℂ => spaceLift F ψ (H y.1 i y.2)) (q.1, 2 * Real.pi * q.2, 0)
        (0, 0, 1)
    have h := (((hK i q.1 (2 * Real.pi * q.2)).differentiableAt (by simp)).hasFDerivAt.comp
      ((2 * Real.pi * q.2, 0) : ℝ × ℂ) (hasFDerivAt_prodMk_right q.1 _)).fderiv
    exact DFunLike.congr_fun h _
  let P : ℝ → SpatialFramedLink := fun u => readPair g (hr u)
  refine areMoveRelated_of_isIsotopicVia (e := Equiv.refl _) ?_ fun _ => Iff.rfl
  refine SpatialFramedLink.isIsotopicVia_of_family (F := readPair g h0) (G := readPair g h1)
    (Equiv.refl _) (H := fun k u => (P u).curve k) (W := fun k u => (P u).framing k)
    (fun k => ?_) (fun k => ?_) (fun k u => (P u).periodic k) (fun k u => (P u).deriv_ne_zero k)
    (fun u => (P u).eq_imp) (fun k u => (P u).isFraming k) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) fun _ => rfl
  · refine Fin.addCases (fun a => ?_) (fun i => ?_) k
    · convert ((F.smooth a).comp contDiff_snd) using 1
      funext p
      exact
        congrFun (SpatialFramedLink.join_curve_left (isApart_readLink g (hr p.1)) a) p.2
    · convert (hc i) using 1
      funext p
      exact
        congrFun (SpatialFramedLink.join_curve_right (isApart_readLink g (hr p.1)) i) p.2
  · refine Fin.addCases (fun a => ?_) (fun i => ?_) k
    · convert ((F.isFraming a).smooth.comp contDiff_snd) using 1
      funext p
      exact
        congrFun (SpatialFramedLink.join_framing_left (isApart_readLink g (hr p.1)) a) p.2
    · convert (hv i) using 1
      funext p
      exact
        congrFun (SpatialFramedLink.join_framing_right (isApart_readLink g (hr p.1)) i) p.2

end HandleCalculus

end
