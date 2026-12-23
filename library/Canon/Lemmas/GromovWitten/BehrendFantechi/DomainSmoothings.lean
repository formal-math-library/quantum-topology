/-
The moving deformations of the domain of a fixed map as smoothings of nodes at the vertices.
-/
import Canon.Lemmas.GromovWitten.BehrendFantechi.GraphJets
import Canon.Lemmas.GromovWitten.FixedMaps.DefRepresentation

/-!
# Smoothings of the nodes at the vertices

The infinitesimal deformations of the domain of a fixed stable map that the torus moves smooth the
nodes at which covers end.  So they are families of smoothings of the nodes at the vertices.

## Main definition

* `GromovWitten.FixedMaps.smoothingEquiv`: the deformations as smoothings.

## Main results

* `GromovWitten.FixedMaps.smoothingEquiv_action`, `GromovWitten.FixedMaps.smoothingEquiv_map`,
  `GromovWitten.FixedMaps.tendsTo_iff_smoothingEquiv`: the torus, isomorphisms and limits.
-/

open StableMappingClass.Moduli GromovWitten.TorusKnotBrane
open scoped Nat

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d a b e : ℕ} (Γ : FixedGraph g d 0 a b e)

/-- The marked points of the curves at the vertices are the ends of covers. -/
theorem bijective_endMark : Function.Bijective fun s : CurveEnd Γ ![] =>
    (⟨⟨_, s.2⟩, endMark s⟩ : Σ v : CurveVertex Γ ![], Fin (numPoints Γ ![] v.1)) := by
  constructor
  · intro s t h
    have h1 := congrArg (fun p : Σ v : CurveVertex Γ ![], Fin (numPoints Γ ![] v.1) =>
      (slots Γ ![] p.1.1)[(p.2 : ℕ)]?) h
    exact Subtype.ext (Sum.inl_injective (Option.some_injective _
      ((getElem?_endMark s).symm.trans (h1.trans (getElem?_endMark t)))))
  · rintro ⟨⟨v, hv⟩, i⟩
    have hi : (i : ℕ) < (slots Γ ![] v).length := i.2.trans_eq (if_neg hv)
    obtain ⟨k, s, hs, rfl, -⟩ := exists_slots_getElem_eq v ⟨i, hi⟩
    exact ⟨⟨(k, s), hv⟩, Sigma.ext rfl (heq_of_eq (Fin.ext ((List.getElem?_inj hi nodup_slots).1
      ((List.getElem?_eq_some_iff.2 ⟨hi, hs⟩).trans (getElem?_endMark ⟨(k, s), hv⟩).symm)).symm))⟩

/-- The summands of the bundle of the moving deformations are the nodes at the vertices. -/
private def toVertexNode : (defBundle Γ ![] (d ! : ℕ)).index → Σ v, VertexNode Γ v
  | ⟨false, s, _⟩ => ⟨_, .inl ⟨endMark s, s.2⟩⟩
  | ⟨true, v, _⟩ => ⟨v, .inr ⟨(), v.2⟩⟩

private theorem bijective_toVertexNode : Function.Bijective (toVertexNode Γ) := by
  constructor
  · let r (p : Σ v, VertexNode Γ v) :
        Option (Σ v : CurveVertex Γ ![], Fin (numPoints Γ ![] v.1)) :=
      Sum.elim (fun i => some ⟨⟨p.1, i.2⟩, i.1⟩) (fun _ => none) p.2
    rintro ⟨_ | _, i, ⟨⟩⟩ ⟨_ | _, j, ⟨⟩⟩ h
    · obtain rfl := (bijective_endMark Γ).1 (Option.some_injective _ (congrArg r h))
      rfl
    · exact absurd (congrArg r h) (Option.some_ne_none _)
    · exact absurd (congrArg r h).symm (Option.some_ne_none _)
    · obtain rfl : i = j := Subtype.ext (congrArg Sigma.fst h)
      rfl
  · rintro ⟨v, ⟨i, hv⟩ | ⟨⟨⟩, hv⟩⟩
    · obtain ⟨s, hs⟩ := (bijective_endMark Γ).2 ⟨⟨v, hv⟩, i⟩
      exact ⟨⟨false, s, ()⟩, congrArg (fun p : Σ v : CurveVertex Γ ![], Fin (numPoints Γ ![] v.1) =>
        (⟨p.1.1, .inl ⟨p.2, p.1.2⟩⟩ : Σ v, VertexNode Γ v)) hs⟩
    · exact ⟨⟨true, ⟨v, hv⟩, ()⟩, rfl⟩

private theorem endWeight_eq {v : Fin a ⊕ Fin b} {s : Fin e × Bool} {p : ℕ}
    (hs : (slots Γ ![] v)[p]? = some (.inl s)) : endWeight Γ (d ! : ℕ) s =
      (if v.isRight then -1 else 1) * ((d ! / placeDegree Γ v p : ℕ) : ℂ) := by
  obtain rfl := slotVertex_of_getElem? hs
  rw [placeDegree, hs, isRight_slotVertex, endWeight, Nat.cast_div (degree_dvd_factorial Γ _)
    (Nat.cast_ne_zero.2 (Γ.degree_pos _).ne')]
  split_ifs <;> ring

private theorem weight_defBundle (i : (defBundle Γ ![] (d ! : ℕ)).index) :
    (defBundle Γ ![] (d ! : ℕ)).weight i = (if (toVertexNode Γ i).1.isRight then -1 else 1) *
      (nodeExponent Γ _ (toVertexNode Γ i).2 : ℂ) := by
  obtain ⟨_ | _, i, ⟨⟩⟩ := i
  · exact endWeight_eq Γ (getElem?_endMark i)
  · have hl : 2 ≤ (slots Γ ![] i.1).length := i.2.2.symm.trans_le (card_coverEnds_le _)
    have hp (p) (hp : p < 2) : ∃ s, (slots Γ ![] i.1)[p]? = some (Sum.inl s) := by
      obtain ⟨k, s, hs, -⟩ := exists_slots_getElem_eq i.1 ⟨p, hp.trans_le hl⟩
      exact ⟨(k, s), List.getElem?_eq_some_iff.2 ⟨_, hs⟩⟩
    obtain ⟨s, hs⟩ := hp 0 two_pos
    obtain ⟨t, ht⟩ := hp 1 one_lt_two
    have hst : s ≠ t := by
      rintro rfl
      exact zero_ne_one ((List.getElem?_inj (two_pos.trans_le hl) nodup_slots).1 (hs.trans ht.symm))
    have h : coverEnds Γ ![] i.1 = {s, t} := by
      refine (Finset.eq_of_subset_of_card_le (fun x hx => ?_)
        (i.2.2.trans (Finset.card_pair hst).symm).le).symm
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact slotVertex_of_getElem? hs
      · obtain rfl := Finset.mem_singleton.1 hx
        exact slotVertex_of_getElem? ht
    refine (Finset.sum_congr h fun _ _ => rfl).trans ((Finset.sum_pair hst).trans ?_)
    rw [endWeight_eq Γ hs, endWeight_eq Γ ht, ← mul_add, ← Nat.cast_add]
    rfl

private theorem forall_vertexNode {P : ∀ v, VertexNode Γ v → Prop} : (∀ v j, P v j) ↔
    ∀ i : (defBundle Γ ![] (d ! : ℕ)).index, P _ (toVertexNode Γ i).2 :=
  ⟨fun h _ => h _ _, fun h v j => ((bijective_toVertexNode Γ).2 ⟨v, j⟩).elim fun i hi =>
    (congrArg (fun p : Σ v, VertexNode Γ v => P p.1 p.2) hi).mp (h i)⟩

/-- The fibres of the summands are the lines in which the nodes are smoothed. -/
private def fibreEquiv (C : ∀ v, StableNodalCurve (Γ.genus v) (numPoints Γ ![] v)) :
    (defBundle Γ ![] (d ! : ℕ)).fibre C ≃ₗ[ℂ]
      ∀ v (j : VertexNode Γ v), (nodeLine Γ v j).fibre (C v) :=
  (LinearEquiv.piCongrRight fun i => match i with
    | ⟨false, _, _⟩ => .refl ℂ _
    | ⟨true, _, _⟩ => .refl ℂ _) ≪≫ₗ
  LinearEquiv.piCongrLeft ℂ (fun p : Σ v, VertexNode Γ v => (nodeLine Γ p.1 p.2).fibre (C p.1))
    (Equiv.ofBijective _ (bijective_toVertexNode Γ)) ≪≫ₗ
  LinearEquiv.piCurry ℂ fun v j => (nodeLine Γ v j).fibre (C v)

private theorem fibreEquiv_inl {C : ∀ v, StableNodalCurve (Γ.genus v) (numPoints Γ ![] v)}
    (x : (defBundle Γ ![] (d ! : ℕ)).fibre C) (s : CurveEnd Γ ![]) :
    fibreEquiv Γ C x _ (.inl ⟨endMark s, s.2⟩) = x ⟨false, s, ()⟩ :=
  Equiv.piCongrLeft_apply_apply
    (fun p : Σ v, VertexNode Γ v => (nodeLine Γ p.1 p.2).fibre (C p.1))
    (Equiv.ofBijective _ (bijective_toVertexNode Γ)) _ ⟨false, s, ()⟩

private theorem fibreEquiv_inr {C : ∀ v, StableNodalCurve (Γ.genus v) (numPoints Γ ![] v)}
    (x : (defBundle Γ ![] (d ! : ℕ)).fibre C) (v : DoublePoint Γ ![]) :
    fibreEquiv Γ C x v.1 (.inr ⟨(), v.2⟩) = x ⟨true, v, ()⟩ :=
  Equiv.piCongrLeft_apply_apply
    (fun p : Σ v, VertexNode Γ v => (nodeLine Γ p.1 p.2).fibre (C p.1))
    (Equiv.ofBijective _ (bijective_toVertexNode Γ)) _ ⟨true, v, ()⟩

variable {Γ}

/-- **The moving deformations of the domain** as families of smoothings of the nodes at the
vertices. -/
def smoothingEquiv (A : AssembledMap Γ ![]) :
    (NaturalRepresentation.movingDeformations Γ ![] (d ! : ℕ)).space A ≃ₗ[ℂ]
      ∀ v (j : VertexNode Γ v), (nodeLine Γ v j).fibre (A.part v) :=
  A.isAssembly.defEquiv (A.isRotation (d ! : ℕ)) (Nat.cast_ne_zero.2 d.factorial_ne_zero) ≪≫ₗ
    fibreEquiv Γ A.part

/-- A node at the end of a cover is smoothed by the vector at this end. -/
theorem smoothingEquiv_endMark (A : AssembledMap Γ ![]) (x) (s : CurveEnd Γ ![]) :
    smoothingEquiv A x _ (.inl ⟨endMark s, s.2⟩) = A.isAssembly.endVector s x.1 :=
  fibreEquiv_inl Γ _ s

private theorem smoothingEquiv_inr (A : AssembledMap Γ ![]) (x) (v : DoublePoint Γ ![]) :
    smoothingEquiv A x v.1 (.inr ⟨(), v.2⟩) = A.isAssembly.defEquiv (A.isRotation (d ! : ℕ))
      (Nat.cast_ne_zero.2 d.factorial_ne_zero) x ⟨true, v, ()⟩ :=
  fibreEquiv_inr Γ _ v

/-- The weights of the torus on the smoothings, if that on the tangent line at `0` is `d!`. -/
theorem smoothingEquiv_action (A : AssembledMap Γ ![]) (x v) (j : VertexNode Γ v) :
    smoothingEquiv A ((NaturalRepresentation.movingDeformations Γ ![] (d ! : ℕ)).action A x) v j =
      ((if v.isRight then -1 else 1) * (nodeExponent Γ v j : ℂ)) • smoothingEquiv A x v j := by
  revert v
  refine (forall_vertexNode Γ).2 fun i => ?_
  rw [← weight_defBundle]
  have h1 := A.isAssembly.defEquiv_deformationAction (A.isRotation (d ! : ℕ))
    (Nat.cast_ne_zero.2 d.factorial_ne_zero) x
  obtain ⟨_ | _, i, ⟨⟩⟩ := i
  · exact (smoothingEquiv_endMark A _ i).trans ((congrFun h1 ⟨false, i, ()⟩).trans
      (congrArg ((defBundle Γ ![] (d ! : ℕ)).weight _ • ·) (smoothingEquiv_endMark A x i).symm))
  · exact (smoothingEquiv_inr A _ i).trans ((congrFun h1 _).trans
      (congrArg ((defBundle Γ ![] (d ! : ℕ)).weight _ • ·) (smoothingEquiv_inr A x i).symm))

/-- Isomorphisms of fixed maps carry smoothings to smoothings. -/
theorem smoothingEquiv_map {A A' : AssembledMap Γ ![]} (I : A.Iso A') (x v) (j : VertexNode Γ v) :
    smoothingEquiv A' ((NaturalRepresentation.movingDeformations Γ ![] (d ! : ℕ)).map I x) v j =
      (nodeLine Γ v j).map (I.part v) (I.isNodalIso v) (smoothingEquiv A x v j) := by
  revert v
  refine (forall_vertexNode Γ).2 ?_
  have h1 := A.isAssembly.defEquiv_map A'.isAssembly (Nat.cast_ne_zero.2 d.factorial_ne_zero)
    (A.isRotation (d ! : ℕ)) (A'.isRotation _) I.isIso I.isNodalIso I.domain_curve I.domain_cover
      (x := x) (x' := (NaturalRepresentation.movingDeformations Γ ![] (d ! : ℕ)).map I x) rfl
  rintro ⟨_ | _, i, ⟨⟩⟩
  · exact (smoothingEquiv_endMark A' _ i).trans ((congrFun h1 ⟨false, i, ()⟩).trans
      (congrArg ((tangentBundle (endMark i)).map _ _) (smoothingEquiv_endMark A x i).symm))
  · exact (smoothingEquiv_inr A' _ i).trans ((congrFun h1 _).trans (smoothingEquiv_inr A x i).symm)

/-- Deformations converge when the smoothings of all nodes do. -/
theorem tendsTo_iff_smoothingEquiv {A : AssembledMap Γ ![]} {D : ℕ → AssembledMap Γ ![]}
    {h : ∀ v k, (A.part v).carrier → ((D k).part v).carrier}
    (H : ∀ v, IsNearLimit (A.part v) (fun k => (D k).part v) (h v)) (x x₀) :
    (NaturalRepresentation.movingDeformations Γ ![] (d ! : ℕ)).TendsTo h x x₀ ↔
      ∀ v (j : VertexNode Γ v), (nodeLine Γ v j).TendsToVector (h v)
        (fun k => smoothingEquiv (D k) (x k) v j) (smoothingEquiv A x₀ v j) := by
  refine (tendsTo_movingDeformations_iff (Nat.cast_ne_zero.2 d.factorial_ne_zero) H x x₀).trans
    (Iff.trans (forall_congr' ?_) (forall_vertexNode Γ).symm)
  rintro ⟨_ | _, i, ⟨⟩⟩
  · exact Iff.of_eq (congrArg₂ ((tangentBundle (endMark i)).TendsToVector (h _))
      (funext fun k => (smoothingEquiv_endMark (D k) _ i).symm) (smoothingEquiv_endMark A _ i).symm)
  · exact Iff.of_eq (congrArg₂ ((CurveBundle.trivial _ _ fun _ : Unit => 1).TendsToVector (h _))
      (funext fun k => (smoothingEquiv_inr (D k) _ i).symm) (smoothingEquiv_inr A _ i).symm)

end GromovWitten.FixedMaps
