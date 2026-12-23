import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.FinalTransport
import Canon.Lemmas.InfinityCat.Proofs.LeftFibrationDescent
import Canon.Lemmas.InfinityCat.SolutionSet.CompactSolutionSet
import Canon.Lemmas.InfinityCat.UnderVertex.Basic

/-!
# The universal property of corepresented left fibrations over a localised base

Let `L : C ⟶ D` be a localisation, surjective on vertices, and `a` the image of a vertex `c` of
`C`.  A left fibration over `C` that transports by equivalences along the inverted edges, with a
point `u` over `c`, receives a map over `C` from the pullback of the arrows out of `a`, which
takes the identity of `a` to the component of `u`.

## Main results

* `InfinityCat.exists_map_of_isLocalizationAt`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {C D X : SSet.{u}}

/-- **A point of a left fibration that inverts the localised edges extends to a map out of the
pullback of the arrows out of its image.** -/
theorem exists_map_of_isLocalizationAt [Quasicategory C] [Quasicategory D] {L : C ⟶ D}
    {S : C _⦋1⦌ → Prop} (hL : IsLocalizationAt S L)
    (hsurj : Function.Surjective (L.app (op ⦋0⦌))) {q : X ⟶ C} (hq : SSet.leftFibrations q)
    (hS : ∀ σ, S σ → ∀ F, IsAssociatedFunctor q (Edge.mk' σ) F → IsEquivalence F)
    (c : C _⦋0⦌) (u : X _⦋0⦌) (hu : q.app _ u = c)
    (z : (pullback (underVertex.forget (L.app _ c)) L : SSet.{u}) _⦋0⦌)
    (hz : (pullback.fst _ _ : _ ⟶ underVertex (L.app _ c)).app _ z =
      underVertex.idVertex (L.app _ c))
    (hz' : (pullback.snd (underVertex.forget (L.app _ c)) L).app _ z = c) :
    ∃ g : pullback (underVertex.forget (L.app _ c)) L ⟶ X, g ≫ q = pullback.snd _ _ ∧
      ∃ e : X _⦋1⦌, X.δ 1 e = u ∧ X.δ 0 e = g.app _ z ∧ q.app _ e = C.σ 0 c := by
  obtain ⟨M, q', N, t, r, Ψ, hq', sq, hr, hΨ⟩ := exists_descended_leftFibration hL hsurj hq hS
  obtain ⟨hΨq, Φ, hΦ, -, hΦΨ⟩ := id hΨ
  let a := L.app _ c
  let u' : M _⦋0⦌ := t.app _ (Φ.app _ u)
  have hu' : q'.app _ u' = a := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋0⦌)) (Φ.app _ u)).trans ?_
    exact congrArg (L.app _)
      ((ConcreteCategory.congr_hom (NatTrans.congr_app hΦ (op ⦋0⦌)) u).trans hu)
  have := leftAnodyne_ι₀ (underVertex a) q' hq'
  have comm : CommSq (SSet.const u' : underVertex a ⟶ M)
      (ι₀ : underVertex a ⟶ underVertex a ⊗ Δ[1]) q'
      (underVertex.collapse a ≫ underVertex.forget a) := ⟨by
    rw [SSet.const_comp, hu', ← Category.assoc, underVertex.ι₀_collapse, SSet.const_comp,
      underVertex.forget_idVertex]⟩
  let G : underVertex a ⟶ M := ι₁ ≫ comm.lift
  have hG : G ≫ q' = underVertex.forget a := by
    rw [Category.assoc, comm.fac_right, ← Category.assoc, underVertex.ι₁_collapse,
      Category.id_comp]
  let gN : pullback (underVertex.forget a) L ⟶ N :=
    sq.lift (pullback.fst _ _ ≫ G) (pullback.snd _ _)
      (by rw [Category.assoc, hG, pullback.condition])
  refine ⟨gN ≫ Ψ, by rw [Category.assoc, hΨq, sq.lift_snd], ?_⟩
  -- the edge of the lifted collapse at the identity, over the degenerate edge at `c`
  let ε : M _⦋1⦌ := yonedaEquiv (lift (SSet.const (underVertex.idVertex a)) (𝟙 Δ[1]) ≫ comm.lift)
  have hε : q'.app _ ε = L.app _ (C.σ 0 c) := by
    rw [σ_naturality_apply]
    refine (yonedaEquiv_comp _ _).symm.trans ?_
    rw [Category.assoc, comm.fac_right, ← Category.assoc]
    have hc : lift (SSet.const (underVertex.idVertex a)) (𝟙 Δ[1]) ≫ underVertex.collapse a =
        SSet.const (underVertex.idVertex a) := by
      rw [show lift (SSet.const (underVertex.idVertex a)) (𝟙 Δ[1]) =
        lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 Δ[1]) ≫ SSet.const (underVertex.idVertex a) ▷ Δ[1] by
          rw [lift_whiskerRight, Category.id_comp],
        Category.assoc, underVertex.const_collapse, SSet.comp_const]
    rw [hc, SSet.const_comp, underVertex.forget_idVertex]
    exact yonedaEquiv_const_one _
  obtain ⟨η, hη₁, hη₂⟩ : ∃ η : N _⦋1⦌, t.app _ η = ε ∧ r.app _ η = C.σ 0 c :=
    Limits.Types.exists_of_isPullback (sq.map ((CategoryTheory.evaluation _ _).obj (op ⦋1⦌))) ε
      (C.σ 0 c) hε
  have hv : ∀ (v w : N _⦋0⦌), t.app _ v = t.app _ w → r.app _ v = r.app _ w → v = w :=
    fun v w => app_ext_of_isPullback sq
  have h₁ : N.δ 1 η = Φ.app _ u := by
    refine hv _ _ ?_ ?_
    · rw [δ_naturality_apply, hη₁]
      change M.δ 1 ε = u'
      exact (δ_one_component comm.lift _).trans
        ((congrArg (fun φ : underVertex a ⟶ M => φ.app _ (underVertex.idVertex a))
          comm.fac_left).trans (SSet.const_app_vertex u' _))
    · rw [δ_naturality_apply, hη₂]
      exact (δ_comp_σ_succ_apply 0 c).trans
        ((ConcreteCategory.congr_hom (NatTrans.congr_app hΦ (op ⦋0⦌)) u).trans hu).symm
  have h₀ : N.δ 0 η = gN.app _ z := by
    refine hv _ _ ?_ ?_
    · rw [δ_naturality_apply, hη₁]
      refine Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app
        (sq.lift_fst (pullback.fst _ L ≫ G) _ _) (op ⦋0⦌)) z).trans (congrArg (G.app _) hz)).symm
      exact δ_zero_component comm.lift _
    · rw [δ_naturality_apply, hη₂]
      exact (δ_comp_σ_self_apply 0 c).trans
        ((ConcreteCategory.congr_hom (NatTrans.congr_app (sq.lift_snd _ _ _) (op ⦋0⦌)) z).trans
          hz').symm
  obtain ⟨-, h, hh₀, hh₁, hh, hcomp⟩ := hΦΨ
  obtain ⟨w₁, hw₁, hw⟩ := hcomp u
  have hqu : ((Φ ≫ Ψ) ≫ q).app _ u = c := by
    rw [Category.assoc, hΨq, hΦ]
    exact hu
  have : KanComplex (fibre q c : SSet.{u}) := SSet.leftFibrations.kanComplex_vertexFibre hq c
  let F := (fibre q c : SSet.{u})
  let a₁ : F _⦋1⦌ := ⟨w₁.1, (congrArg (fun v => (fibre q v).obj (op ⦋1⦌)) hqu) ▸ w₁.2⟩
  let a₂ : F _⦋1⦌ := ⟨Ψ.app _ η, mem_fibre_of_app_eq (SimplexCategory.σ 0)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hΨq (op ⦋1⦌)) η).trans hη₂)⟩
  have hsrc : F.δ 1 a₁ = F.δ 1 a₂ := Subtype.ext (by
    change X.δ 1 w₁.1 = X.δ 1 (Ψ.app _ η)
    rw [hw₁, δ_one_component, hh₀, ← δ_naturality_apply, h₁]
    rfl)
  obtain ⟨I⟩ := (isInvertibleEdge_of_kanComplex (Edge.mk' a₁)).nonempty_invStruct
  obtain ⟨e⟩ := nonempty_edge_trans I.inv ((Edge.mk' a₂).ofEq hsrc.symm rfl)
  refine ⟨e.edge.1, ?_, ?_, ?_⟩
  · refine (congrArg Subtype.val e.src_eq).trans ?_
    change X.δ 0 w₁.1 = u
    rw [hw₁, δ_zero_component, hh₁]
    rfl
  · refine (congrArg Subtype.val e.tgt_eq).trans ?_
    change X.δ 0 (Ψ.app _ η) = (gN ≫ Ψ).app _ z
    rw [← δ_naturality_apply, h₀]
    rfl
  · obtain ⟨f, hf⟩ := e.edge.2
    obtain rfl : f = (SimplexCategory.σ 0).op :=
      Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
    exact hf.symm

end InfinityCat
