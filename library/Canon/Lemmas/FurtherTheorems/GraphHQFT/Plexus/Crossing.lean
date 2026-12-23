import Canon.Lemmas.DefectTQFT.GCentre.EnhancedBraiding
import Canon.Lemmas.FurtherTheory.GraphHQFT.ActionIso
import Canon.FurtherTheorems.GraphHQFT.StateSum

/-!
# Crossings of the strands of a plexus

The crossing of a strand with a face in front of it, by the inverse of the enhanced braiding.
-/

universe w w' v' v'' v u' u

noncomputable section

namespace FurtherTheory.GraphHQFT

open CategoryTheory MonoidalCategory TensorCat DefectTQFT

theorem signedIso_refl {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (X : C) : ∀ (e : Bool), signedIso (𝟭 C) (Iso.refl X) (rfl : e = e) = Iso.refl (signed e X)
  | true => rfl
  | false => by
    refine Iso.ext (signedIso_eq _ _ _ _ ?_)
    simp only [Iso.refl_hom, Functor.LaxMonoidal.id_μ, Functor.OplaxMonoidal.id_η, Functor.id_map,
      Category.comp_id, Category.id_comp]
    exact (congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _)

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  {S : BraidedGCrossed k G γ.GCentre}

/-- An isomorphism of colours passes a crossing. -/
theorem signedIso_comp_enhancedBraiding_inv (hS : IsGCentreConstruction γ S) {g : G} {A : C}
    (hA : γ.component g A) {U V : γ.GCentre} (f : U ≅ (S.action.F g⁻¹).obj V)
    (f' : V ≅ (S.action.F g).obj U)
    (hf : transIso (S.action.invCompIso g) f' f = Iso.refl V) (e : Bool) :
    A ◁ (signedIso (S.action.F g⁻¹) f (rfl : e = e)).hom.f ≫
        (hS.enhancedBraiding hA (signed e V)).inv =
      (hS.inverseBraiding hA (signed e U)).hom ≫
        (signedIso (S.action.F g) f' (rfl : e = e)).inv.f ▷ A := by
  have h := signedIso_transIso (S.action.invCompIso g) f' f (rfl : e = e) (rfl : e = e) rfl
  rw [hf, signedIso_refl] at h
  have h' : (S.action.F g).map (signedIso (S.action.F g⁻¹) f (rfl : e = e)).hom ≫
      (S.action.invCompIso g).hom.app (signed e V) =
        (signedIso (S.action.F g) f' (rfl : e = e)).inv := by
    rw [← cancel_epi (signedIso (S.action.F g) f' (rfl : e = e)).hom, Iso.hom_inv_id]
    exact (congrArg Iso.hom h).symm
  have h'' : ((S.action.F g).map (signedIso (S.action.F g⁻¹) f (rfl : e = e)).hom).f ≫
      ((S.action.invCompIso g).hom.app (signed e V)).f =
        (signedIso (S.action.F g) f' (rfl : e = e)).inv.f := congrArg (fun m => m.f) h'
  rw [← hS.inverseBraiding_comp, reassoc_of% hS.inverseBraiding_naturality_right, ← h'',
    comp_whiskerRight]

variable {X : Type v'} [TopologicalSpace X] {x : X} (φ : FundamentalGroup.Concat X x ≃* G)

namespace GGraph

variable {P : GGraph X x} {p q q' : P.Point}

theorem elem_trans (β : P.Detour p q) (δ : P.Detour q q') :
    elem φ (p := p) (q := q') (β.trans δ) = elem φ β * elem φ δ := by
  obtain ⟨f, hf⟩ := Quotient.exists_rep P.mapClass
  have aux : ∀ {a b c : X} (ha : a = x) (hb : b = x) (hc : c = x)
      (α : Path.Homotopic.Quotient a b) (β : Path.Homotopic.Quotient b c),
      (α.trans β).cast ha.symm hc.symm =
        (α.cast ha.symm hb.symm).trans (β.cast hb.symm hc.symm) := by
    rintro _ _ _ rfl rfl rfl α β
    simp
  simp only [elem, ← hf]
  change φ _ = φ _ * φ _
  rw [← map_mul]
  refine congrArg φ (congrArg MulOpposite.op ?_)
  obtain ⟨β, rfl⟩ := Path.Homotopic.Quotient.mk_surjective β
  obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective δ
  refine Eq.trans ?_ (aux (f.2 p.1 p.2) (f.2 q.1 q.2) (f.2 q'.1 q'.2) (.mk (β.map f.1.continuous))
    (.mk (δ.map f.1.continuous)))
  exact congrArg (fun γ => Path.Homotopic.Quotient.cast (.mk γ) _ _)
    (Path.map_trans β δ f.1.continuous)

theorem elem_refl : elem φ (p := p) (q := p) (.refl p.1) = 1 := by
  have h := elem_trans φ (p := p) (q := p) (q' := p) (.refl p.1) (.refl p.1)
  rw [Path.Homotopic.Quotient.trans_refl] at h
  exact left_eq_mul.1 h

/-- The detour back between two tracks. -/
theorem elem_trans_symm {w : ↥P.graph.supportᶜ} {γ : Path.Homotopic.Quotient p.1 w}
    {γ' : Path.Homotopic.Quotient q.1 w} (β : P.Detour p q) (hβ : β.trans γ' = γ) :
    elem φ (p := q) (q := p) (γ'.trans γ.symm) = (elem φ β)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← elem_trans, ← Path.Homotopic.Quotient.trans_assoc, hβ,
    Path.Homotopic.Quotient.trans_symm, elem_refl]

end GGraph

/-- Opposite detours give inverse isomorphisms of colours. -/
theorem Precolouring.transIso_iso {P : GGraph X x} {φ : FundamentalGroup.Concat X x ≃* G}
    {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    {S : BraidedGCrossed k G D} (u : Precolouring S φ P) {p q : P.Point} {r : Fin P.graph.arcs}
    (β : P.Detour p q) (δ : P.Detour q p) (hβδ : β.trans δ = .refl p.1) (γ : P.Track p (.inl r))
    (γ' : P.Track q (.inl r)) (hβ : β.trans γ' = γ) (hδ : δ.trans γ = γ') {g : G}
    (hg : GGraph.elem φ β = g) (hg' : GGraph.elem φ δ = g⁻¹) :
    transIso (S.action.invCompIso g) (u.iso β γ' γ hβ g hg) (u.iso δ γ γ' hδ g⁻¹ hg') =
      Iso.refl (u.colour γ) := by
  have key : ∀ (ρ : P.Detour p p) (h : ρ = .refl p.1) (c : G) (hc : c = 1) (h₁ h₂),
      u.iso ρ γ γ h₁ c h₂ ≪≫ (S.action.congrIso hc).app _ ≪≫ S.action.unitIso.app _ =
        Iso.refl (u.colour γ) := by
    rintro _ rfl _ rfl h₁ h₂
    rw [u.iso_refl]
    ext
    simp [GroupAction.congrIso]
  rw [← key (β.trans δ) hβδ (g * g⁻¹) (mul_inv_cancel g)
    (by rw [hβδ, Path.Homotopic.Quotient.refl_trans]) (by rw [GGraph.elem_trans, hg, hg']),
    u.iso_trans β δ γ γ' γ g g⁻¹ hβ hδ _ hg hg']
  ext
  simp [transIso, GroupAction.invCompIso]

namespace ColouredXGraph

variable {φ} {P : ColouredXGraph S φ} {Q : StateSumPresentation P.toXGraph}
  (hS : IsGCentreConstruction γ S) (l : P.graph.Leg) {A : C}

/-- The crossing by the inverse of the enhanced braiding, for a detour between the two tracks of the
arc. -/
theorem crossing_eq (β : P.Detour (Q.point (.inr l.1)) (Q.point (.inl l.tip.1)))
    (hβ : β.trans (Q.track (.inl l.tip.1)) = GGraph.leg (Q.track (.inr l.1)) l.2.1 l.2.2) {g : G}
    (hg : GGraph.elem φ β = g) (hA : γ.component g A) :
    crossing hS l A = (hS.inverseBraiding hA _).hom ≫ (signedIso (S.action.F g)
      (P.colouring.iso β (Q.track (.inl l.tip.1)) (GGraph.leg (Q.track (.inr l.1)) l.2.1 l.2.2) hβ g
        hg) rfl).inv.f ▷ A := by
  let γ' := GGraph.leg (Q.track (.inr l.1)) l.2.1 l.2.2
  let δ : P.Detour (Q.point (.inl l.tip.1)) (Q.point (.inr l.1)) :=
    (Q.track (.inl l.tip.1)).trans γ'.symm
  have hδ : δ.trans γ' = Q.track (.inl l.tip.1) := by
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  have hβδ : β.trans δ = .refl _ := by
    rw [← Path.Homotopic.Quotient.trans_assoc, hβ, Path.Homotopic.Quotient.trans_symm]
  have hδg : GGraph.elem φ δ = g⁻¹ := by rw [← hg, GGraph.elem_trans_symm φ β hβ]
  have key : ∀ (a : G) (ha : a = g) (h₁ : GGraph.elem φ δ = a⁻¹),
      (open scoped Classical in if h : γ.component a A then
        A ◁ (signedIso (S.action.F a⁻¹) (P.colouring.iso δ γ' _ hδ a⁻¹ h₁) rfl).hom.f ≫
          (hS.enhancedBraiding h (signed (l.tip.2 != false) _)).inv else 0) =
      (hS.inverseBraiding hA _).hom ≫
        (signedIso (S.action.F g) (P.colouring.iso β _ γ' hβ g hg) rfl).inv.f ▷ A := by
    rintro _ rfl h₁
    rw [dif_pos hA]
    exact signedIso_comp_enhancedBraiding_inv hS hA _ _
      (P.colouring.transIso_iso β δ hβδ _ _ hβ hδ hg h₁) _
  exact key _ (by rw [hδg, inv_inv]) (inv_inv _).symm

/-- There is no crossing with a face of another degree than that of the detour. -/
theorem crossing_eq_zero (β : P.Detour (Q.point (.inr l.1)) (Q.point (.inl l.tip.1)))
    (hβ : β.trans (Q.track (.inl l.tip.1)) = GGraph.leg (Q.track (.inr l.1)) l.2.1 l.2.2)
    (hA : ¬ γ.component (GGraph.elem φ β) A) : crossing (Q := Q) hS l A = 0 := by
  refine dif_neg fun h => hA ?_
  rwa [GGraph.elem_trans_symm φ β hβ, inv_inv] at h

end ColouredXGraph

end FurtherTheory.GraphHQFT
end
