import Canon.Lemmas.DerivedGeometry.SmoothDescent.CoveredDescent
import Canon.Lemmas.DerivedGeometry.SmoothDescent.FlatCoverDescent
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.FullyFaithfulSection
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SlicePushout

/-!
# Initial triples from initial vertices of fibre products

Let `z : Z ⟶ K` and `p : A ⟶ K` be left fibrations, both with initial vertices, and let `w` be an
initial vertex of their fibre product.  An edge of `A` from the initial vertex to the value of `w`
lies over an arrow of `K` out of the image of the initial vertex, and that arrow, with the value
of `w` in `Z`, is an initial triple: the slice of `K` under the image corepresents the same left
fibration as `A`, and two lifts of an arrow from one initial vertex differ by a vertical edge.

## Main results

* `FoundationalLemmas.SigmaInfinity.isStronglyInitial_triple`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat SSet.ArrowRetraction

noncomputable section

namespace FoundationalLemmas.SigmaInfinity

variable {K Z A : SSet.{u}}

/-- The vertex `0` of the interval is strongly initial. -/
theorem isStronglyInitial_interval_zero :
    IsStronglyInitial (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) := by
  have := SSet.ChainColimit.quasicategory_stdSimplex.{u} 1
  refine isStronglyInitial_of_leftAnodyne ?_
  rw [SSet.yonedaEquiv_symm_zero]
  exact InfinityCat.leftAnodyne_start

/-- The segments of an arrow from its start, as a path in the slice under the start. -/
theorem exists_slicePath {y y' : K _⦋0⦌} (β : Edge y y') :
    ∃ κ : (Δ[1] : SSet.{u}) ⟶ altSlice (SSet.const y : (Δ[0] : SSet.{u}) ⟶ K),
      κ ≫ altSlice.forget _ = SSet.yonedaEquiv.symm β.edge ∧
      κ.app _ (stdSimplex.obj₀Equiv.symm 0) =
        altSlice.coconeVertexOf (p := (SSet.const y : (Δ[0] : SSet.{u}) ⟶ K))
          (SSet.const y) y (SSet.comp_const _ _) (SSet.comp_const _ _) ∧
      κ.app _ (stdSimplex.obj₀Equiv.symm 1) = altSlice.edgeVertex y β := by
  let b := SSet.yonedaEquiv.symm β.edge
  have hb₀ : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) ≫ b =
      SSet.const y := by
    rw [SSet.const_comp, SSet.yonedaEquiv_symm_app_vertex_zero]
    exact congrArg SSet.const β.src_eq
  have hm₀ : (ι₀ : (Δ[1] : SSet.{u}) ⟶ _) ≫ InitialVertex.minMap =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := lift_comp_minMap_const_zero _
  have hm₁ : (ι₁ : (Δ[1] : SSet.{u}) ⟶ _) ≫ InitialVertex.minMap = 𝟙 _ :=
    lift_comp_minMap_const_one _
  let κ := altSlice.lift (p := (SSet.const y : (Δ[0] : SSet.{u}) ⟶ K))
    ((snd _ _ ▷ Δ[1]) ≫ InitialVertex.minMap ≫ b) b
    (by rw [ι₀_comp_assoc, reassoc_of% hm₀, hb₀, comp_const, comp_const])
    (by rw [ι₁_comp_assoc, reassoc_of% hm₁])
  have hκ : κ ▷ Δ[1] ≫ altSlice.cylinder y = InitialVertex.minMap ≫ b := by
    rw [altSlice.lift_cylinder, ← comp_whiskerRight_assoc, lift_snd, id_whiskerRight,
      Category.id_comp]
  have hκb : κ ≫ altSlice.forget _ = b := altSlice.lift_forget' _ _ _ _
  have hat : ∀ i : Fin 2, SSet.yonedaEquiv.symm (κ.app _ (stdSimplex.obj₀Equiv.symm i)) ▷ Δ[1] ≫
      altSlice.cylinder y = (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
        ▷ Δ[1] ≫ InitialVertex.minMap ≫ b := fun i => by
    rw [SSet.yonedaEquiv_symm_zero, ← SSet.const_comp, comp_whiskerRight, Category.assoc, hκ]
  have hlift : ∀ i : Fin 2,
      (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ Δ[1] =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (snd _ _) := fun i => by
    ext : 1 <;> simp [comp_const]
  refine ⟨κ, hκb, ?_, ?_⟩
  · refine SSet.yonedaEquiv.symm.injective (altSlice.hom_ext_cylinder ((hat 0).trans ?_) ?_)
    · refine Eq.trans ?_ (Eq.symm (show SSet.yonedaEquiv.symm
        (altSlice.coconeVertexOf (p := (SSet.const y : (Δ[0] : SSet.{u}) ⟶ K))
          (SSet.const y) y (SSet.comp_const _ _) (SSet.comp_const _ _)) ▷ Δ[1] ≫
            altSlice.cylinder y = SSet.const y by ext d ⟨o, t⟩; rfl))
      rw [hlift, ← Category.assoc, SSet.lift_const_zero_comp_minMap,
        SSet.const_comp, SSet.yonedaEquiv_symm_app_vertex_zero]
      exact congrArg SSet.const β.src_eq
    · rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero, SSet.const_comp,
        SSet.const_comp]
      refine congrArg SSet.const ?_
      rw [← NatTrans.comp_app_apply, hκb]
      exact ((SSet.yonedaEquiv_symm_app_vertex_zero β.edge).trans β.src_eq).trans
        (SSet.yonedaEquiv_const y).symm
  · refine SSet.yonedaEquiv.symm.injective (altSlice.hom_ext_cylinder ((hat 1).trans ?_) ?_)
    · rw [altSlice.edgeVertex_cylinder, hlift, ← Category.assoc,
        SSet.lift_const_one_comp_minMap]
    · rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero, SSet.const_comp,
        SSet.const_comp]
      refine congrArg SSet.const ?_
      rw [← NatTrans.comp_app_apply, hκb]
      exact ((SSet.yonedaEquiv_symm_app_vertex_one β.edge).trans β.tgt_eq).trans
        (DerivedGeometry.forget_app_edgeVertex β).symm

variable [Quasicategory K] {z : Z ⟶ K} {p : A ⟶ K}

/-- Vertices of left fibrations joined by vertical paths give vertices of the fibre product that
are strongly initial together. -/
theorem isStronglyInitial_of_vertical {X : SSet.{u}} {q : X ⟶ K} (hz : leftFibrations z)
    (hq : leftFibrations q) {c c' : (pullback z q) _⦋0⦌} (hc : IsStronglyInitial c)
    (H₁ : (Δ[1] : SSet.{u}) ⟶ Z) (H₂ : (Δ[1] : SSet.{u}) ⟶ X) {k : K _⦋0⦌}
    (h₁ : H₁ ≫ z = SSet.const k) (h₂ : H₂ ≫ q = SSet.const k)
    (a₀ : H₁.app _ (stdSimplex.obj₀Equiv.symm 0) = (pullback.fst z q).app _ c)
    (a₁ : H₁.app _ (stdSimplex.obj₀Equiv.symm 1) = (pullback.fst z q).app _ c')
    (b₀ : H₂.app _ (stdSimplex.obj₀Equiv.symm 0) = (pullback.snd z q).app _ c)
    (b₁ : H₂.app _ (stdSimplex.obj₀Equiv.symm 1) = (pullback.snd z q).app _ c') :
    IsStronglyInitial c' := by
  have hP := SSet.leftFibrations.fst_comp_pullback hz hq
  have := hP.innerFibration
  have : Quasicategory (pullback z q) :=
    quasicategory_of_innerFibration (pullback.fst z q ≫ z)
  let H := pullback.lift H₁ H₂ (h₁.trans h₂.symm)
  have hv : ∀ (v : (Δ[1] : SSet.{u}) _⦋0⦌) (d : (pullback z q) _⦋0⦌),
      H₁.app _ v = (pullback.fst z q).app _ d → H₂.app _ v = (pullback.snd z q).app _ d →
        H.app _ v = d := fun v d e₁ e₂ => by
    refine SSet.yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_) <;>
      rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, ← NatTrans.comp_app_apply]
    · rw [pullback.lift_fst, e₁]
    · rw [pullback.lift_snd, e₂]
  let E : Edge c c' := (InfinityCat.edgeOfHom H).ofEq (hv _ c a₀ b₀) (hv _ c' a₁ b₁)
  have hE : (pullback z q).IsInvertibleEdge E.edge := by
    refine hP.isInvertibleEdge_of_map_id (z := k) ?_
    refine (SSet.yonedaEquiv_comp H (pullback.fst z q ≫ z)).symm.trans ?_
    rw [pullback.lift_fst_assoc, h₁, SSet.yonedaEquiv_const_one]
    rfl
  obtain ⟨I⟩ := hE
  exact hc.of_invStruct (I.ofEq (hom' := E) rfl)

omit [Quasicategory K] in
/-- Two paths from a strongly initial vertex over one path of the base end in vertices joined by a
vertical path. -/
theorem exists_vertical_path {X : SSet.{u}} {q : X ⟶ K} (hq : leftFibrations q)
    (ρ ρ' : (Δ[1] : SSet.{u}) ⟶ X) (h : ρ ≫ q = ρ' ≫ q)
    (h₀ : ρ.app _ (stdSimplex.obj₀Equiv.symm 0) = ρ'.app _ (stdSimplex.obj₀Equiv.symm 0)) :
    ∃ H : (Δ[1] : SSet.{u}) ⟶ X,
      H.app _ (stdSimplex.obj₀Equiv.symm 0) = ρ.app _ (stdSimplex.obj₀Equiv.symm 1) ∧
      H.app _ (stdSimplex.obj₀Equiv.symm 1) = ρ'.app _ (stdSimplex.obj₀Equiv.symm 1) ∧
      H ≫ q = SSet.const (q.app _ (ρ.app _ (stdSimplex.obj₀Equiv.symm 1))) := by
  obtain ⟨G, g₀, g₁, hG⟩ := SSet.leftFibrations.exists_homotopy_of_isStronglyInitial hq
    isStronglyInitial_interval_zero ρ ρ' h h₀
  refine ⟨lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ G, ?_, ?_, ?_⟩
  · rw [← g₀]
    exact congrArg (G.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl)
      (SSet.stdSimplex.ext _ _ fun _ => rfl))
  · rw [← g₁]
    exact congrArg (G.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl)
      (SSet.stdSimplex.ext _ _ fun _ => rfl))
  · rw [Category.assoc, hG, lift_fst_assoc, SSet.const_comp]
    rfl

/-- **An arrow under the image of an initial vertex, lifted along a left fibration to an initial
vertex of a fibre product, gives an initial triple.** -/
theorem isStronglyInitial_triple (hz : leftFibrations z) (hp : leftFibrations p)
    {z₀ : Z _⦋0⦌} (hz₀ : IsStronglyInitial z₀) {a₀ : A _⦋0⦌} (ha₀ : IsStronglyInitial a₀)
    {w : (pullback z p) _⦋0⦌} (hw : IsStronglyInitial w) (ρ : (Δ[1] : SSet.{u}) ⟶ A)
    (hρ₀ : ρ.app _ (stdSimplex.obj₀Equiv.symm 0) = a₀)
    (hρ₁ : ρ.app _ (stdSimplex.obj₀Equiv.symm 1) = (pullback.snd z p).app _ w)
    {y : K _⦋0⦌} (hy : p.app _ a₀ = y)
    (t : (arrowTriples (SSet.const y : (Δ[0] : SSet.{u}) ⟶ K) z) _⦋0⦌)
    (hta : lift (SSet.const t) (𝟙 Δ[1]) ≫ toHomotopy (tripleArrow _ z) = ρ ≫ p)
    (htz : (tripleEnd (SSet.const y : (Δ[0] : SSet.{u}) ⟶ K) z).app _ t =
      (pullback.fst z p).app _ w) : IsStronglyInitial t := by
  let S := altSlice (SSet.const y : (Δ[0] : SSet.{u}) ⟶ K)
  let F := altSlice.forget (SSet.const y : (Δ[0] : SSet.{u}) ⟶ K)
  have hF : leftFibrations F := altSlice.leftFibrations_forget _
  obtain ⟨f₁, f₂, hf₁, hf₂, hfz, hfa, hc⟩ :=
    SSet.leftFibrations.exists_maps_isStronglyInitial_pullback hz hp hz hF hz₀ ha₀ hz₀
      (HomInitial.isStronglyInitial_identity y) (q₁ := z) (q₂ := F) rfl
      ((SSet.yonedaEquiv_const y).trans hy.symm) hw
  let β : Edge y (p.app _ ((pullback.snd z p).app _ w)) :=
    (InfinityCat.edgeOfHom (ρ ≫ p)).ofEq ((congrArg (p.app _) hρ₀).trans hy)
      (congrArg (p.app _) hρ₁)
  obtain ⟨κ, hκ, hκ₀, hκ₁⟩ := exists_slicePath β
  obtain ⟨H₂, a₀', a₁', hH₂⟩ := exists_vertical_path hF (ρ ≫ f₂) κ
    (by
      rw [Category.assoc, hf₂, hκ]
      exact (SSet.yonedaEquiv.symm_apply_apply _).symm)
    (((congrArg (f₂.app _) hρ₀).trans hfa).trans hκ₀.symm)
  obtain ⟨G, g₀, g₁, hG⟩ := SSet.leftFibrations.exists_homotopy_of_isStronglyInitial hz hz₀
    f₁ (𝟙 Z) (by rw [hf₁, Category.id_comp]) hfz
  let z₁ := (pullback.fst z p).app _ w
  let H₁ : (Δ[1] : SSet.{u}) ⟶ Z := lift (SSet.const z₁) (𝟙 _) ≫ G
  have hk : p.app _ ((pullback.snd z p).app _ w) = z.app _ z₁ :=
    congrArg (fun φ : pullback z p ⟶ K => φ.app _ w) pullback.condition.symm
  have hH₁ : H₁ ≫ z = SSet.const (z.app _ z₁) := by
    rw [Category.assoc, hG, hf₁, lift_fst_assoc, SSet.const_comp]
  have hH₂' : H₂ ≫ F = SSet.const (z.app _ z₁) := by
    rw [hH₂, ← hk]
    refine congrArg SSet.const ?_
    change ((ρ ≫ f₂) ≫ F).app _ _ = _
    rw [Category.assoc, hf₂]
    exact congrArg (p.app _) hρ₁
  obtain ⟨c, hc₁, hc₂⟩ : ∃ c : (pullback z F) _⦋0⦌, (pullback.fst z F).app _ c = z₁ ∧
      (pullback.snd z F).app _ c = altSlice.edgeVertex y β := by
    refine ⟨SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm z₁)
      (SSet.yonedaEquiv.symm (altSlice.edgeVertex y β)) ?_), ?_, ?_⟩
    · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
      exact congrArg _ (hk.symm.trans (DerivedGeometry.forget_app_edgeVertex β).symm)
    · rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
    · rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
  have hci : IsStronglyInitial c := by
    refine isStronglyInitial_of_vertical hz hF hc H₁ H₂ hH₁ hH₂' ?_ ?_ ?_ ?_
    · rw [← NatTrans.comp_app_apply _ (pullback.fst z F), pullback.lift_fst,
        NatTrans.comp_app_apply,
        ← g₀]
      refine congrArg (G.app _) (Prod.ext ?_ (SSet.stdSimplex.ext _ _ fun _ => rfl))
      exact InfinityCat.const_app_vertex (X := (Δ[1] : SSet.{u})) z₁ _
    · rw [hc₁]
      refine Eq.trans ?_ (congrArg (fun φ : Z ⟶ Z => φ.app _ z₁) g₁)
      refine congrArg (G.app _) (Prod.ext ?_ (SSet.stdSimplex.ext _ _ fun _ => rfl))
      exact InfinityCat.const_app_vertex (X := (Δ[1] : SSet.{u})) z₁ _
    · rw [← NatTrans.comp_app_apply _ (pullback.snd z F), pullback.lift_snd, a₀']
      exact congrArg (f₂.app _) hρ₁
    · rw [hc₂, ← hκ₁, a₁']
  obtain ⟨t', ht', hta', htz'⟩ := exists_triple_of_slice hci
  suffices t = t' from this ▸ ht'
  refine SSet.yonedaEquiv.symm.injective (triples_ext (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (toHomotopy_injective ?_) ?_)
  · have hpt : lift (SSet.const t) (𝟙 Δ[1]) ≫ toHomotopy (tripleArrow _ z) =
        lift (SSet.const t') (𝟙 Δ[1]) ≫ toHomotopy (tripleArrow _ z) := by
      refine SSet.yonedaEquiv.injective (Eq.trans ?_ hta'.symm)
      rw [hta, hc₂, DerivedGeometry.slicePointEdge_edgeVertex]
      rfl
    rw [toHomotopy_comp, toHomotopy_comp, SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero]
    ext d ⟨o, s⟩
    have e := congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ K => φ.app d s) hpt
    exact e
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, htz, htz', hc₁]

end FoundationalLemmas.SigmaInfinity
