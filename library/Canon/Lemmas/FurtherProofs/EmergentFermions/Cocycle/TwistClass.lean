import Canon.Lemmas.FurtherProofs.EmergentFermions.Cocycle.InvariantClass

/-!
# The class of a supergroup whose Majorana layer is the twist

Stacks of invariant cocycles add their classes.  The cocycle whose Majorana layer is the twist gives
the pullback of a class of the point.
-/

open CategoryTheory Opposite HigherFusion StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions

variable {S : FiniteSupergroup.{0}} {x y : Supersimplex S.carrier}

/-- Stacks add classes. -/
theorem IsInvariant.cls_stack (hx : IsInvariant (move S) x) (hy : IsInvariant (move S) y)
    (h : y.parity = x.parity) : (hx.stack hy h).cls = hx.cls + hy.cls := by
  refine ((existsUnique_addCommGroup (classifyingSuperspace S)).choose_spec.1 _ _ _
    fun c b p => isStack_iff.2 ?_).symm
  let v : Fin (c.unop.len + 1) → S.carrier := vertexElement (θ := parityInvolution S) p.2
  exact ⟨congrArg (fun γ i j => γ (v i) (v j)) h, rfl⟩

variable (S) in
/-- The class of a supergroup whose Majorana layer is the twist. -/
noncomputable def twistClass : supercohomologyFour.obj (op (classifyingSuperspace S)) :=
  SSet.π₀.mk (twistMap (classifyingSuperspace S))

theorem map_twistClass : (supercohomologyFour.map (classifyingMap S.toPoint).op).hom
    (twistClass FiniteSupergroup.point) = twistClass S := rfl

/-- Two maps of superspaces whose Majorana layers are the twists have the same class. -/
theorem mk_eq_of_ofTwist {X : Superspace.{0}}
    {f g : (Superspace.mapSpace X supercohomologySpace).obj (op (SimplexCategory.mk 0))}
    (hf : ∀ {c : SimplexCategoryᵒᵖ} p, value (c := c) f p = ofTwist (value f p).parity)
    (hg : ∀ {c : SimplexCategoryᵒᵖ} p, value (c := c) g p = ofTwist (value g p).parity) :
    SSet.π₀.mk f = SSet.π₀.mk g := by
  refine mk_eq_mk ![f, g]
    (fun w x => ofTwist fun i j => if w i = 0 then (x 0).parity i j else (x 1).parity i j)
    (fun φ w x => rfl) (fun p w x => ?_) hf hg
  have h1 : (fun i j => if w i = 0 then (translate p (x 0)).parity i j else
      (translate p (x 1)).parity i j) = fun i j =>
        (if w i = 0 then (x 0).parity i j else (x 1).parity i j) + (p i + p j) := by
    funext i j
    split_ifs <;> rfl
  exact (congrArg ofTwist h1).trans (Supersimplex.ext rfl (twist_add _ _) rfl rfl)

theorem cls_ofTwist {γ : S.carrier → S.carrier → ZMod 2}
    (hγ : ∀ p q g a b, γ (move S p g a) (move S q g b) = γ a b + (p + q)) :
    (IsInvariant.ofTwist hγ).cls = twistClass S :=
  mk_eq_of_ofTwist (fun _ => rfl) fun _ => rfl

end FurtherProofs.EmergentFermions
