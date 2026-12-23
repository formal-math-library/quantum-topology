import Canon.Lemmas.InfinityCat.ConeExtension
import Canon.Lemmas.InfinityCat.CoCartesianTransportRel

/-!
# Moving a homotopy into the fibres of a coCartesian fibration

For a coCartesian fibration `p : X ⟶ S` over a quasicategory, a homotopy onto a diagram is pushed
forward along its image in `S` to a homotopy that lies in the fibres and has the same end.  It
does not change over a simplicial subset of the diagram where it lies in the fibres already.

## Main results

* `InfinityCat.IsCoCartesianFibration.exists_homotopy_over`: the pushed homotopy.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X S K : SSet.{u}}

/-- In a coCartesian fibration over a quasicategory a homotopy onto a diagram moves into the
fibres, with the same end, without moving where it lies in the fibres already. -/
theorem IsCoCartesianFibration.exists_homotopy_over {p : X ⟶ S} [Quasicategory S]
    (hp : IsCoCartesianFibration p) (x : K ⟶ X) (H : K ⊗ Δ[1] ⟶ X) (hH : ι₁ ≫ H = x)
    (A : K.Subcomplex) (hHp : (A.ι ▷ Δ[1]) ≫ H ≫ p = fst _ _ ≫ A.ι ≫ x ≫ p) :
    ∃ H' : K ⊗ Δ[1] ⟶ X, H' ≫ p = fst _ _ ≫ x ≫ p ∧ ι₁ ≫ H' = x ∧
      (A.ι ▷ Δ[1]) ≫ H' = (A.ι ▷ Δ[1]) ≫ H := by
  have := hp.1
  let top : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] :=
    mapOfPair ⟨fun w => max w.1 w.2, fun a b h => max_le_max h.1 h.2⟩
  let M : Δ[1] ⊗ (K ⊗ Δ[1]) ⟶ S :=
    lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ top) ≫ H ≫ p
  let fixedPart : (K ⊗ Δ[1] : SSet.{u}).Subcomplex :=
    A.preimage (fst _ _) ⊔ (stdSimplex.face {1}).preimage (snd _ _)
  have hone : ∀ (d : SimplexCategoryᵒᵖ) (a : K.obj d),
      H.app d (a, endSimplex d 1) = x.app d a := fun d a =>
    congrArg (fun φ : K ⟶ X => φ.app d a) hH
  have hfix : ∀ (d : SimplexCategoryᵒᵖ) a r, (a, r) ∈ fixedPart.obj d → ∀ t,
      p.app d (H.app d (a, r)) = p.app d (H.app d (a, top.app d (t, r))) := by
    intro d a r h t
    rcases h with h | h
    · have h' := fun w => congrArg
        (fun φ : (A : SSet.{u}) ⊗ Δ[1] ⟶ S => φ.app d (⟨a, h⟩, w)) hHp
      exact (h' r).trans (h' (top.app d (t, r))).symm
    · obtain ⟨⟨q⟩⟩ := d
      refine congrArg (fun w => p.app _ (H.app _ (a, w))) (stdSimplex.ext _ _ fun l => ?_)
      have hr := Finset.mem_singleton.1 ((stdSimplex.mem_face_iff _ r).1 h l)
      exact (max_eq_right ((Fin.le_last _).trans hr.ge)).symm
  obtain ⟨Φ, hΦp, hΦi, hΦ₀, -⟩ := hp.exists_transport_of_mono fixedPart.ι H M
    (snd _ _ ≫ fixedPart.ι ≫ H) (by
      ext d ⟨a, r⟩
      refine congrArg (fun t => p.app d (H.app d (a, t))) (stdSimplex.ext _ _ fun l => ?_)
      exact max_eq_right (Fin.zero_le _))
    (by ext d ⟨t, ⟨⟨a, r⟩, h⟩⟩; exact hfix d a r h t)
    (by rw [lift_snd_assoc, Category.id_comp])
    (fun k => by
      rw [lift_snd_assoc, const_comp]
      refine isCoCartesianEdge_of_invStruct p ⟨(Edge.InvStruct.invStructId ((fixedPart.ι ≫ H).app _ k)).ofEq ?_⟩
      rw [Edge.id_edge]
      exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => X.map r.op _) (Subsingleton.elim _ _))
  have hΦi' : ∀ d a r, (a, r) ∈ fixedPart.obj d →
      Φ.app d (endSimplex d 1, (a, r)) = H.app d (a, r) := fun d a r h =>
    congrArg (fun φ : Δ[1] ⊗ (fixedPart : SSet.{u}) ⟶ X =>
      φ.app d (endSimplex d 1, ⟨(a, r), h⟩)) hΦi
  refine ⟨lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ Φ, ?_, ?_, ?_⟩
  · rw [Category.assoc, hΦp]
    ext d ⟨a, r⟩
    refine Eq.trans ?_ (congrArg (p.app d) (hone d a))
    exact congrArg (fun w => p.app d (H.app d (a, w)))
      (stdSimplex.ext _ _ fun l => max_eq_left (Fin.le_last _))
  · ext d a
    refine (hΦi' d a _ (Or.inr ?_)).trans (hone d a)
    obtain ⟨⟨q⟩⟩ := d
    exact (stdSimplex.mem_face_iff _ _).2 fun _ => Finset.mem_singleton.2 rfl
  · ext d ⟨⟨a, ha⟩, t⟩
    exact hΦi' d a t (Or.inl ha)

end InfinityCat
