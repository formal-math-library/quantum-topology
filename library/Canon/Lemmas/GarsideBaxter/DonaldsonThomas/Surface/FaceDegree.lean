/-
Faces of two triangulations read with one orientation and lifted to one drawn cover.
-/
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.DrawingDegree
import Canon.Lemmas.QuantumTrace.Orientation.LiftOrder
import Canon.Lemmas.Surface.IdealTriangulation.DisjointFaces
import Canon.Surface.IdealTriangulation.FaceMapFamily
import Canon.TopManifold.OrientationPreserving

/-!
# Lifted faces of triangulations oriented alike

Let one triangle `D`, with an orientation, be the model of the faces, and let the characteristic
maps of the faces of two triangulations of `M ∖ P` all preserve orientation from `D` to `M`.
Then, in a drawing of the cover in the disc, the lifted faces of the two triangulations all have
one local sign, so their vertices follow each other in one sense on the circle.

## Main results

* `GarsideBaxter.DonaldsonThomas.HasDegree.eq_iff_isOrientationPreservingAt`: a change of
  parameter keeps the degree exactly where it preserves orientation.
* `GarsideBaxter.DonaldsonThomas.exists_faceDegree`: all such faces have one degree.
* `GarsideBaxter.DonaldsonThomas.sbtw_lift_iff`: their lifts have vertices in one sense.
-/

open AlgebraicTopology CategoryTheory Set Metric Filter Topology TopManifold Surface
open FareySet.IdealTriangulation (vertexFilter)

universe u

namespace GarsideBaxter.DonaldsonThomas

/-- The open triangle with the corners `0`, `1` and `i`, in the universe `u`. -/
def planeTriangle : Set (ULift.{u} ℂ) :=
  {z | 0 < z.down.re ∧ 0 < z.down.im ∧ z.down.re + z.down.im < 1}

/-- The open plane triangle is open. -/
theorem isOpen_planeTriangle : IsOpen planeTriangle.{u} := by
  refine IsOpen.inter ?_ (IsOpen.inter ?_ ?_)
  · exact isOpen_lt continuous_const (Complex.continuous_re.comp continuous_uliftDown)
  · exact isOpen_lt continuous_const (Complex.continuous_im.comp continuous_uliftDown)
  · exact isOpen_lt ((Complex.continuous_re.comp continuous_uliftDown).add
      (Complex.continuous_im.comp continuous_uliftDown)) continuous_const

/-- The open plane triangle is connected. -/
theorem isPreconnected_planeTriangle : IsPreconnected planeTriangle.{u} := by
  have h : Convex ℝ {w : ℂ | 0 < w.re ∧ 0 < w.im ∧ w.re + w.im < 1} :=
    (convex_halfSpace_re_gt 0).inter ((convex_halfSpace_im_gt 0).inter
      (convex_halfSpace_lt (f := fun w : ℂ => w.re + w.im)
        (Complex.reLm + Complex.imLm).isLinear 1))
  have e : planeTriangle.{u} =
      Homeomorph.ulift.symm '' {w : ℂ | 0 < w.re ∧ 0 < w.im ∧ w.re + w.im < 1} := by
    ext z
    exact ⟨fun hz => ⟨z.down, hz, rfl⟩, fun ⟨x, hx, hxz⟩ => hxz ▸ hx⟩
  rw [e]
  exact h.isPreconnected.image _ (Homeomorph.continuous _).continuousOn

variable {X : Type u} [TopologicalSpace X]
  {ν : ∀ c : ULift.{u} ℂ, homologyAlong ℤ ({c} : Set (ULift.{u} ℂ)) 2}
  {μ : ∀ x : X, homologyAlong ℤ ({x} : Set X) 2}

/-- **A change of parameter keeps the degree exactly where it preserves orientation.** -/
theorem HasDegree.eq_iff_isOrientationPreservingAt [T1Space X]
    (hsign : ∀ (g : ℂ → ℂ) {U : Set (ULift.{u} ℂ)}, IsOpen U → ∀ (G : U → ULift.{u} ℂ)
      (hc : Continuous G) (hi : Function.Injective G),
      (∀ v, (G v).down = g (v : ULift.{u} ℂ).down) →
      ∀ (v : U) (α : homologyAlong ℤ ({v} : Set U) 2),
        (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective v 2).hom α
            = ν v →
          (IsOrientationPreservingAt g (v : ULift.{u} ℂ).down →
            (homologyAlong.map ℤ G hc hi v 2).hom α = ν (G v)) ∧
          (¬IsOrientationPreservingAt g (v : ULift.{u} ℂ).down →
            (homologyAlong.map ℤ G hc hi v 2).hom α = -ν (G v)))
    {q q' : ULift.{u} ℂ → X} {V V' : Set (ULift.{u} ℂ)} {a c : ℤ} (h : HasDegree ν μ q V a)
    (h' : HasDegree ν μ q' V' c) (hgen : ∀ x, Submodule.span ℤ {μ x} = ⊤) (hV : IsOpen V)
    (hq : IsOpenEmbedding (V.domRestrict q)) (hνgen : ∀ z, Submodule.span ℤ {ν z} = ⊤)
    (hV' : IsOpen V') {g : ℂ → ℂ} (G : V' → V) (hc : Continuous G) (hi : Function.Injective G)
    (hG : ∀ v : V', (G v : ULift.{u} ℂ).down = g (v : ULift.{u} ℂ).down)
    (hq' : ∀ v : V', q' (v : ULift.{u} ℂ) = q (G v)) (v : V') :
    c = a ↔ IsOrientationPreservingAt g (v : ULift.{u} ℂ).down := by
  refine ⟨fun e => HasDegree.isOrientationPreservingAt hsign h (e ▸ h') hgen hV hq hνgen hV' G hc hi
    hG hq' v, fun hop => ?_⟩
  obtain ⟨hqc, hqi, h⟩ := h
  obtain ⟨hqc', hqi', h'⟩ := h'
  obtain ⟨α, hα⟩ := (homologyAlong.bijective_map ℤ (Subtype.val : V' → ULift.{u} ℂ)
    hV'.isOpenEmbedding_subtypeVal v 2).2 (ν v)
  have hβ := h (G v) ((homologyAlong.map ℤ G hc hi v 2).hom α) (by
    rw [homologyAlong.map_map]
    exact (hsign g hV' (fun v => (G v : ULift.{u} ℂ)) (continuous_subtype_val.comp hc)
      (Subtype.val_injective.comp hi) hG v α hα).1 hop)
  rw [homologyAlong.map_map] at hβ
  have key : ∀ (F : V' → X) (hF : Continuous F) (hFi : Function.Injective F),
      F = V'.domRestrict q' →
        (homologyAlong.map ℤ F hF hFi v 2).hom α = c • μ (F v) := by
    rintro _ hF hFi rfl
    exact h' v α hα
  exact injective_zsmul_of_span_eq_top hgen hV hq (G v)
    ((key _ _ _ (funext fun w => (hq' w).symm)).symm.trans hβ)

variable {M : Type u} [TopologicalSpace M] {P : Finset M} {F F' E E' : Type*}

/-- **All faces oriented alike have one degree.**  The model `D` of the faces is read in the plane
triangle; a map of `D` that preserves orientation carries its degree to the surface. -/
theorem exists_faceDegree {D : Type u} [TopologicalSpace D] (τ : IdealTriangulation D Unit (Fin 3))
    (o₀ : TopManifold.Orientation 2 D) (o : TopManifold.Orientation 2 M)
    (hνc : IsLocallyConsistent ℤ 2 ν) :
    ∃ c : ℤ, ∀ (f : D → M), o₀.PreservesOn o f univ →
      ∀ Q : ULift.{u} ℂ → ↥(manifoldInterior 2 M),
        (∀ z ∈ planeTriangle, (Q z : M) = f (τ.faceMap () (complexTriangle z.down))) →
          HasDegree ν (fun x => (o.toFun x).val) Q planeTriangle c := by
  have hinj : Function.Injective fun p : Unit × Fin 3 => τ.side p.1 p.2 := by
    rintro ⟨⟨⟩, k⟩ ⟨⟨⟩, l⟩ h
    have : Function.Injective (τ.side ()) := Finite.injective_iff_surjective.2 fun e => by
      obtain ⟨⟨⟩, j, hj⟩ := τ.side_surjective e
      exact ⟨j, hj⟩
    exact Prod.ext rfl (this h)
  -- the model is read in the plane by an open embedding
  set j : planeTriangle.{u} → D := fun z => τ.faceMap () (complexTriangle z.1.down)
  have hcT : ∀ z : planeTriangle.{u}, (complexTriangle z.1.down : Fin 3 → ℝ) =
      ![1 - z.1.down.re - z.1.down.im, z.1.down.re, z.1.down.im] := fun z =>
    coe_complexTriangle z.2.1 z.2.2.1.le z.2.2.2
  have hcTc : Continuous fun z : planeTriangle.{u} => complexTriangle z.1.down :=
    continuousOn_complexTriangle.comp_continuous
      (continuous_uliftDown.comp continuous_subtype_val) fun z => ⟨z.2.1, z.2.2.1.le, z.2.2.2⟩
  have hcTe : IsOpenEmbedding fun z : planeTriangle.{u} => complexTriangle z.1.down := by
    refine .of_continuous_injective_isOpenMap hcTc (fun z z' h => ?_) fun O hO => ?_
    · have e : (complexTriangle z.1.down : Fin 3 → ℝ) = complexTriangle z'.1.down :=
        congrArg Subtype.val h
      rw [hcT, hcT] at e
      exact Subtype.ext (ULift.ext _ _ (Complex.ext (congrFun e 1) (congrFun e 2)))
    · obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
      have hcont : Continuous fun x : idealTriangle =>
          (⟨⟨(x : Fin 3 → ℝ) 1, (x : Fin 3 → ℝ) 2⟩⟩ : ULift.{u} ℂ) := by
        have h : Continuous fun x : idealTriangle =>
            ((x : Fin 3 → ℝ) 1, (x : Fin 3 → ℝ) 2) :=
          ((continuous_apply 1).comp continuous_subtype_val).prodMk
            ((continuous_apply 2).comp continuous_subtype_val)
        exact continuous_uliftUp.comp (Complex.equivRealProdCLM.symm.continuous.comp h)
      convert (hO'.inter isOpen_planeTriangle).preimage hcont using 1
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        have e : (⟨⟨(complexTriangle z.1.down : Fin 3 → ℝ) 1,
            (complexTriangle z.1.down : Fin 3 → ℝ) 2⟩⟩ : ULift.{u} ℂ) = z.1 := by
          rw [hcT]
          exact ULift.ext _ _ rfl
        exact Set.mem_preimage.2 (e ▸ ⟨hz, z.2⟩)
      · rintro ⟨h1, h2⟩
        refine ⟨⟨_, h2⟩, h1, Subtype.ext ?_⟩
        rw [hcT]
        have hs := (mem_idealTriangle_iff.1 x.2).2.1
        funext i
        fin_cases i
        · show 1 - (x : Fin 3 → ℝ) 1 - (x : Fin 3 → ℝ) 2 = (x : Fin 3 → ℝ) 0
          linarith
        · rfl
        · rfl
  have hje : IsOpenEmbedding j :=
    (Surface.IdealTriangulation.isOpenEmbedding_faceMap_of_injective hinj ()).comp hcTe
  have hjm : ∀ z, j z ∈ manifoldInterior 2 D := fun z => fun {_} hb => by
    have hb' := (mem_boundary_iff_of_isOpenEmbedding (n := 2) hje z).1 hb
    rw [boundary_subtype_of_isOpen isOpen_planeTriangle] at hb'
    exact notMem_boundary_of_mem_source
      (Homeomorph.ulift.trans
        Complex.orthonormalBasisOneI.repr.toHomeomorph).toOpenPartialHomeomorph
      (x := z.1) trivial hb'
  set x₀ : ULift.{u} ℂ := ⟨⟨1 / 4, 1 / 4⟩⟩
  have hx₀ : x₀ ∈ planeTriangle.{u} := by
    refine ⟨?_, ?_, ?_⟩ <;> norm_num [x₀]
  classical
  set Q₀ : ULift.{u} ℂ → ↥(manifoldInterior 2 D) := fun z =>
    if h : z ∈ planeTriangle then ⟨j ⟨z, h⟩, hjm _⟩ else ⟨j ⟨x₀, hx₀⟩, hjm _⟩
  have hQ₀ : ∀ z : planeTriangle.{u}, (planeTriangle.domRestrict Q₀ z : D) = j z := fun z =>
    congrArg Subtype.val (dif_pos z.2 : Q₀ z.1 = ⟨j ⟨z.1, z.2⟩, hjm _⟩)
  have hQ₀e : IsOpenEmbedding (planeTriangle.domRestrict Q₀) := by
    have e : Subtype.val ∘ planeTriangle.domRestrict Q₀ = j := funext hQ₀
    refine .of_continuous_injective_isOpenMap
      (Topology.IsInducing.subtypeVal.continuous_iff.2 (e ▸ hje.continuous))
      (fun z z' h => hje.injective (by rw [← hQ₀, ← hQ₀, h])) fun O hO => ?_
    rw [← preimage_image_eq (planeTriangle.domRestrict Q₀ '' O) Subtype.val_injective,
      ← image_comp, e]
    exact (hje.isOpenMap O hO).preimage continuous_subtype_val
  -- local homology of the interior of the model
  have hreg : RegularSpace D :=
    (Surface.IdealTriangulation.isOpenEmbedding_faceMap_of_injective hinj ()).isEmbedding
      |>.toHomeomorphOfSurjective (fun y => by
        obtain ⟨⟨⟩, x, hx⟩ := τ.exists_faceMap_eq y
        exact ⟨x, hx⟩) |>.symm.isEmbedding.toIsInducing.regularSpace
  have hT1 : T1Space D :=
    (Surface.IdealTriangulation.isOpenEmbedding_faceMap_of_injective hinj ()).isEmbedding
      |>.toHomeomorphOfSurjective (fun y => by
        obtain ⟨⟨⟩, x, hx⟩ := τ.exists_faceMap_eq y
        exact ⟨x, hx⟩) |>.symm.isEmbedding.t1Space
  obtain ⟨c, hQc, hQi, hdeg⟩ := exists_hasDegree (ν := ν) hνc (isLocallyConsistent_orientation o₀)
    (fun x => (o₀.toFun x).span_eq_top) isOpen_planeTriangle isPreconnected_planeTriangle hQ₀e
  refine ⟨c, fun f hf Q hQ => ?_⟩
  obtain ⟨hm, hc', hi', hα⟩ := hf
  have hu : ∀ x : ↥(manifoldInterior 2 D), (x : D) ∈ interior (univ : Set D) := fun x => by simp
  set g : ↥(manifoldInterior 2 D) → ↥(manifoldInterior 2 M) := fun x => ⟨f x, hm x (hu x)⟩
  have hgc : Continuous g := hc'.comp (continuous_id.subtype_mk hu)
  have hgi : Function.Injective g := fun x y h =>
    congrArg Subtype.val (hi' (a₁ := ⟨x, hu x⟩) (a₂ := ⟨y, hu y⟩) h)
  have hgμ : ∀ x, (homologyAlong.map ℤ g hgc hgi x 2).hom (o₀.toFun x).val =
      (o.toFun (g x)).val := fun x => by
    obtain ⟨α, h1, h2⟩ := hα ⟨x, hu x⟩
    rw [← h1]
    exact (homologyAlong.map_map ℤ _ continuous_subtype_val Subtype.val_injective g _ hgi _ 2
      α).trans h2
  have hgQ : planeTriangle.domRestrict Q = g ∘ planeTriangle.domRestrict Q₀ :=
    funext fun z => Subtype.ext (by
      show (Q z.1 : M) = f (planeTriangle.domRestrict Q₀ z : D)
      rw [hQ₀ z]
      exact hQ z.1 z.2)
  refine ⟨by rw [hgQ]; exact hgc.comp hQc, by rw [hgQ]; exact hgi.comp hQi, fun v α hv => ?_⟩
  have key : ∀ (H : planeTriangle → ↥(manifoldInterior 2 M)) (hH : Continuous H)
      (hHi : Function.Injective H), H = g ∘ planeTriangle.domRestrict Q₀ →
        (homologyAlong.map ℤ H hH hHi v 2).hom α = c • (o.toFun (H v)).val := by
    rintro _ hH hHi rfl
    refine (homologyAlong.map_map ℤ _ hQc hQi g hgc hgi v 2 α).symm.trans ?_
    rw [hdeg v α hv, map_zsmul, hgμ]
    rfl
  exact key _ _ _ hgQ

variable {C : Type*} {g₀ b : ℕ} {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
  {p : Y → ↥((P : Set M)ᶜ)} {d : Y → ℂ}

/-- **Lifted faces of triangulations oriented alike have one sense.**  In a drawing of a cover in
the disc, lifts of a face of each run into points of the circle that are in one sense. -/
theorem sbtw_lift_iff (hM : Surface.IsOfType M g₀ b 0) {o : TopManifold.Orientation 2 M}
    {D : Type u} [TopologicalSpace D] {τ : IdealTriangulation D Unit (Fin 3)}
    {o₀ : TopManifold.Orientation 2 D} {T : IdealTriangulation ↥((P : Set M)ᶜ) F E}
    {T' : IdealTriangulation ↥((P : Set M)ᶜ) F' E'} {χ : F → D → ↥((P : Set M)ᶜ)}
    {χ' : F' → D → ↥((P : Set M)ᶜ)} (hχ : T.IsFaceMapFamily τ χ) (hχ' : T'.IsFaceMapFamily τ χ')
    (ho : ∀ f, o₀.PreservesOn o (fun x => (χ f x : M)) univ)
    (ho' : ∀ f, o₀.PreservesOn o (fun x => (χ' f x : M)) univ)
    (hp : IsLocalHomeomorph p) (hd : Continuous d) (hdi : Function.Injective d)
    (hd1 : ∀ y, ‖d y‖ < 1) {f : F} {f' : F'} {L L' : idealTriangle → Y}
    (hL : Continuous L) (hL' : Continuous L') (hpL : ∀ z, p (L z) = T.faceMap f z)
    (hpL' : ∀ z, p (L' z) = T'.faceMap f' z) {θ θ' : Fin 3 → Real.Angle}
    (hθ : Function.Injective θ) (hθ' : Function.Injective θ')
    (hLθ : ∀ j, Tendsto (fun z => d (L z)) (vertexFilter j) (𝓝 ((θ j).toCircle : ℂ)))
    (hLθ' : ∀ j, Tendsto (fun z => d (L' z)) (vertexFilter j) (𝓝 ((θ' j).toCircle : ℂ))) :
    sbtw (θ 0) (θ 1) (θ 2) ↔ sbtw (θ' 0) (θ' 1) (θ' 2) := by
  have hman := hM.isTopologicalManifold
  have : T2Space M := hman.2.1
  obtain ⟨ν, hνc, hνgen, hνsign⟩ := exists_planeFamily.{u}
  have hμgen : ∀ x, Submodule.span ℤ {(o.toFun x).val} = ⊤ := fun x => (o.toFun x).span_eq_top
  set I := {x | (p x : M) ∈ manifoldInterior 2 M}
  set x₀ : ℂ := ⟨1 / 4, 1 / 4⟩
  have hx₀ : (⟨x₀⟩ : ULift.{u} ℂ) ∈ planeTriangle.{u} := by
    refine ⟨?_, ?_, ?_⟩ <;> norm_num [x₀]
  have hup : ∀ {w : ℂ}, (⟨w⟩ : ULift.{u} ℂ) ∈ planeTriangle.{u} →
      w ∈ {w : ℂ | 0 < w.re ∧ 0 < w.im ∧ w.re + w.im < 1} := fun h => h
  set D₀ : Set ℂ := {w : ℂ | 0 < w.re ∧ 0 < w.im ∧ w.re + w.im < 1}
  have hD₀ : IsOpen D₀ := isOpen_planeTriangle.{u}.preimage continuous_uliftUp
  -- a lift of a face, read in the plane triangle
  have hgc : ∀ {G : idealTriangle → Y}, Continuous G →
      ContinuousOn (fun w => G (complexTriangle w)) D₀ := fun hG =>
    hG.comp_continuousOn (continuousOn_complexTriangle.mono fun z hz => ⟨hz.1, hz.2.1.le, hz.2.2⟩)
  obtain ⟨-, hLi⟩ := T.continuousOn_injOn_lift f hdi (hd.comp hL) hpL
  obtain ⟨-, hLi'⟩ := T'.continuousOn_injOn_lift f' hdi (hd.comp hL') hpL'
  have hgi : InjOn (fun w => L (complexTriangle w)) D₀ := fun u hu v hv e =>
    hLi hu hv (congrArg d e)
  have hgi' : InjOn (fun w => L' (complexTriangle w)) D₀ := fun u hu v hv e =>
    hLi' hu hv (congrArg d e)
  have hgI : ∀ w ∈ D₀, L (complexTriangle w) ∈ I := fun w hw =>
    apply_mem_manifoldInterior hp hd hdi hD₀ (hgc hL) hgi hw
  have hgI' : ∀ w ∈ D₀, L' (complexTriangle w) ∈ I := fun w hw =>
    apply_mem_manifoldInterior hp hd hdi hD₀ (hgc hL') hgi' hw
  have : Nonempty Y := ⟨L (complexTriangle x₀)⟩
  classical
  set inv := Function.invFun d
  have hinv : ∀ x, inv (d x) = x := Function.leftInverse_invFun hdi
  set W := d '' I
  set q : ULift.{u} ℂ → ↥(manifoldInterior 2 M) := fun z =>
    if hz : (p (inv z.down) : M) ∈ manifoldInterior 2 M then ⟨_, hz⟩
    else ⟨_, hgI x₀ (hup hx₀)⟩
  have hq : ∀ z : ULift.{u} ℂ, z.down ∈ W → (q z : M) = p (inv z.down) := by
    rintro z ⟨y, hy, hyz⟩
    have : (p (inv z.down) : M) ∈ manifoldInterior 2 M := by rw [← hyz, hinv]; exact hy
    simp only [q]
    split_ifs
    rfl
  obtain ⟨a, ha⟩ := exists_drawing_degree hM o hp hd hdi hνc hq
  obtain ⟨c, hc⟩ := exists_faceDegree τ o₀ o hνc
  -- the sense of a lifted face is decided by the two degrees
  suffices key : ∀ (φ : D → ↥((P : Set M)ᶜ)), o₀.PreservesOn o (fun x => (φ x : M)) univ →
      ∀ G : idealTriangle → Y, Continuous G → InjOn (fun w => G (complexTriangle w)) D₀ →
        (∀ w ∈ D₀, G (complexTriangle w) ∈ I) →
        (∀ z, p (G z) = φ (τ.faceMap () z)) →
        (Complex.localSign (fun w => d (G (complexTriangle w))) x₀ = 1 ↔ c = a) by
    have h1 := key (χ f) (ho f) L hL hgi hgI fun z => (hpL z).trans (hχ f z).symm
    have h2 := key (χ' f') (ho' f') L' hL' hgi' hgI' fun z => (hpL' z).trans (hχ' f' z).symm
    rw [T.localSign_lift_eq_one_iff_sbtw f hdi hd1 (hd.comp hL) hpL (hθ.ne (by decide))
      (hθ.ne (by decide)) (hθ.ne (by decide)) hLθ (hup hx₀).1 (hup hx₀).2.1 (hup hx₀).2.2] at h1
    rw [T'.localSign_lift_eq_one_iff_sbtw f' hdi hd1 (hd.comp hL') hpL' (hθ'.ne (by decide))
      (hθ'.ne (by decide)) (hθ'.ne (by decide)) hLθ' (hup hx₀).1 (hup hx₀).2.1 (hup hx₀).2.2] at h2
    exact h1.trans h2.symm
  intro φ hφ G hG hGi hGI hpG
  set κ : ℂ → ℂ := fun w => d (G (complexTriangle w))
  have hκW : ∀ w ∈ D₀, κ w ∈ W := fun w hw => mem_image_of_mem d (hGI w hw)
  have hκc : ContinuousOn κ D₀ := hd.comp_continuousOn (hgc hG)
  set K : ULift.{u} ℂ → ULift.{u} ℂ := fun x => ⟨κ x.down⟩
  have hKc : ContinuousOn K planeTriangle.{u} :=
    continuous_uliftUp.comp_continuousOn (hκc.comp continuous_uliftDown.continuousOn fun x hx => hx)
  obtain ⟨r, hr, hrW, hemb, hdeg⟩ := ha (K ⟨x₀⟩) (hκW x₀ (hup hx₀))
  set B : Set (ULift.{u} ℂ) := planeTriangle ∩ K ⁻¹' ball (K ⟨x₀⟩) r
  have hBo : IsOpen B := hKc.isOpen_inter_preimage isOpen_planeTriangle isOpen_ball
  have hxB : (⟨x₀⟩ : ULift.{u} ℂ) ∈ B := ⟨hx₀, mem_ball_self hr⟩
  set Q : ULift.{u} ℂ → ↥(manifoldInterior 2 M) := fun z => q (K z)
  have hQ : ∀ z ∈ planeTriangle.{u},
      (Q z : M) = φ (τ.faceMap () (complexTriangle z.down)) := fun z hz => by
    rw [show (Q z : M) = p (inv (K z).down) from hq _ (hκW _ hz)]
    show (p (inv (d (G (complexTriangle z.down)))) : M) = _
    rw [hinv, hpG]
  have hQdeg := (hc (fun x => (φ x : M)) hφ Q hQ).mono (V' := B) inter_subset_left
  rw [Complex.localSign]
  have hiff := HasDegree.eq_iff_isOrientationPreservingAt hνsign hdeg hQdeg hμgen isOpen_ball hemb
    hνgen hBo (g := κ) (fun v => ⟨K v, v.2.2⟩)
    (((hKc.mono inter_subset_left).domRestrict).subtype_mk _)
    (fun x y hxy => Subtype.ext (ULift.ext _ _ (hGi x.2.1 y.2.1
      (hdi (congrArg (fun v : ↥(ball (K ⟨x₀⟩) r) => v.1.down) hxy)))))
    (fun _ => rfl) (fun _ => rfl) ⟨⟨x₀⟩, hxB⟩
  rw [hiff]
  show (if IsOrientationPreservingAt κ x₀ then (1 : ℝ) else -1) = 1 ↔ IsOrientationPreservingAt κ x₀
  split_ifs with h <;> simp [h]
  norm_num

end GarsideBaxter.DonaldsonThomas
