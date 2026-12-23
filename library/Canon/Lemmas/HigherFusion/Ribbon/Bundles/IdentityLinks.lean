import Canon.Lemmas.HigherFusion.Ribbon.Bundles.LinkIsomorphisms

/-!
# The link maps of a stratum to itself

The link map of a stratum to itself is the identity, which is a constructible bundle.

## Main results

* `HigherFusion.ConstructibleBundle.isConstructibleMap_refl`
-/

open Set Filter

noncomputable section

namespace HigherFusion

open Region (lower)

/-- The identity of a family of manifolds with walls is a fibre bundle over the walls and over their
complement. -/
theorem FramedFamily.isConstructibleMap_of_eq {Q : ParameterSpace} {W : FramedFamily Q}
    {C : Set Q.Point} {f : Q.Points W.dim → Fin W.dim → ℝ} (hw : W.wall ⊆ W.space)
    (hf : ∀ w ∈ W.space, f w = w.1) : W.IsConstructibleMap W id C f := by
  have h (T : Set (Q.Points W.dim)) (hT : T ⊆ W.space) (p : Prop)
      (hp : ∀ w ∈ T, (w ∈ W.wall ↔ p)) :
      (W.fibres f).IsFibreBundle {z | (z.1, z.2) ∈ T ∧ z.2 ∈ C} := by
    intro b hb
    refine ⟨univ, univ_mem, fun _ => b.1, fun w => w.2.1, ?_, ?_, fun w hw hwT => ?_,
      fun w hw hwT => ?_⟩
    · exact fun _ _ => ⟨fun _ => b.1, .of_forall fun _ => contDiffAt_const, .of_forall fun _ => rfl⟩
    · exact fun _ _ => ⟨fun v => v.2.1, .of_forall fun _ => contDiffAt_snd.fst,
        .of_forall fun _ => rfl⟩
    · obtain ⟨y, z, q⟩ := w
      obtain rfl : y = z := (hf _ hw.1).symm.trans hw.2
      have h₁ := hf _ (hT hb.1)
      exact ⟨⟨hT hb.1, h₁⟩, rfl, (and_iff_left h₁).trans <| (hp _ hb.1).trans <|
        (hp _ hwT.2.1).symm.trans (and_iff_left hw.2).symm⟩
    · have h := hT hwT.2.1
      exact ⟨⟨h, hf _ h⟩, hw.2.symm.trans (hf _ hw.1)⟩
  exact ⟨h _ hw True fun w hw => iff_true_intro hw,
    h _ sdiff_subset False fun w hw => iff_false_intro hw.2⟩

/-- The link map of a stratum to itself is a constructible bundle. -/
theorem ConstructibleBundle.isConstructibleMap_refl {P : ParameterSpace} {n : ℕ}
    (X : ConstructibleBundle P n) (j : Fin (n + 1)) (C : Set (P.prod (.cube j)).Point) :
    (X.unzip j).IsConstructibleMap (X.unzip j) (Prod.map id (lower le_rfl)) C
      (X.link j j le_rfl) :=
  FramedFamily.isConstructibleMap_of_eq (X.isManifold j).subset fun w hw => (X.refl j w hw).1

end HigherFusion

end
