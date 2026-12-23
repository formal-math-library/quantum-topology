/-
Composites of births along systems of circles that are joined by isotopies and slides.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.AlongOrders
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SystemChains

/-!
# Births along joined systems

A composite of births along a system of circles is along every system to which isotopies off the
basepoint and handleslides lead.

## Main results

* `FurtherProofs.FloerNaturality.BendTheory.Arrow.IsAlong.of_move`.
-/

noncomputable section

open CategoryTheory Set Function Canon
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F₀ F : BasedSurface} {G H : Type*} [Group G] [Group H] {c : Set (Set F)} {n : ℕ}

/-- The circles of a numbered system. -/
def circleSet (a : Fin n → SimpleClosedCurve (𝓡 2) F) : Set (Set F) :=
  range fun i => (a i).range

/-- Different circles of a numbered system have different points. -/
theorem IsSystem.injective {a : Fin n → SimpleClosedCurve (𝓡 2) F} (ha : IsSystem a) :
    Function.Injective fun i => (a i).range := fun i j (h : (a i).range = (a j).range) => by
  by_contra hij
  exact disjoint_left.1 (ha.disjoint hij) ⟨0, rfl⟩ (h ▸ ⟨0, rfl⟩)

/-- The circles of a numbered system. -/
theorem IsSystem.isCircleSystem {a : Fin n → SimpleClosedCurve (𝓡 2) F} (ha : IsSystem a) :
    F.IsCircleSystem (circleSet a) where
  finite := finite_range _
  exists_curve := by
    rintro _ ⟨i, rfl⟩
    exact ⟨a i, rfl⟩
  disjoint := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact ha.disjoint fun h => hij (by rw [h])
  notMem := by
    rintro _ ⟨i, rfl⟩
    exact ha.notMem i
  isConnected := by
    rw [circleSet, sUnion_range]
    exact ha.isConnected

/-- The circles of a system are numbered. -/
theorem BasedSurface.IsCircleSystem.exists_isSystem (hc : F.IsCircleSystem c) :
    ∃ (n : ℕ) (a : Fin n → SimpleClosedCurve (𝓡 2) F), IsSystem a ∧ circleSet a = c := by
  have := hc.finite.fintype
  choose γ hγ using fun S : c => hc.exists_curve S S.2
  let e := Fintype.equivFin c
  have h1 : circleSet (fun i => γ (e.symm i)) = c := by
    ext S
    constructor
    · rintro ⟨i, rfl⟩
      exact mem_of_eq_of_mem (hγ (e.symm i)) (e.symm i).2
    · intro hS
      exact ⟨e ⟨S, hS⟩, by simp [hγ]⟩
  refine ⟨_, fun i => γ (e.symm i), ⟨fun i j hij => ?_, fun i => ?_, ?_⟩, h1⟩
  · show Disjoint (γ (e.symm i)).range (γ (e.symm j)).range
    rw [hγ, hγ]
    exact hc.disjoint (e.symm i).2 (e.symm j).2 fun h => hij (e.symm.injective (Subtype.ext h))
  · rw [hγ]
    exact hc.notMem _ (e.symm i).2
  · rw [← sUnion_range, show (range fun i => (γ (e.symm i)).range) = c from h1]
    exact hc.isConnected

/-- The other circles of a numbered system after surgery. -/
theorem IsSystem.after_eq {a : Fin n → SimpleClosedCurve (𝓡 2) F} (ha : IsSystem a) {K : Cut F}
    {i : Fin n} (hK : K.curve.range = (a i).range) :
    K.after (circleSet a) = (fun l => K.cap.toFun '' (a l).range) '' {i}ᶜ := by
  have h1 : circleSet a \ {K.curve.range} = (fun l => (a l).range) '' {i}ᶜ := by
    rw [hK, compl_eq_univ_sdiff, image_sdiff ha.injective, image_univ, image_singleton]
    rfl
  exact (congrArg ((K.cap.toFun '' ·) '' ·) h1).trans (image_image _ _ _)

namespace BendTheory.Arrow

variable {C : Type u} [Category.{v} C] {T : BendTheory C} {P : T.Pair F₀}
  {ι : FundamentalGroup F₀ F₀.point →* G} {κ : G →* H} {ρ : FundamentalGroup F F.point →* G}
  {x : T.Arrow P F}

/-- The circles die. -/
theorem IsAlong.bounds (h : IsAlong ι κ P ρ c x) (hc : F.IsCircleSystem c)
    {γ : SimpleClosedCurve (𝓡 2) F} (hγ : γ.range ∈ c) : Body.Bounds ρ.ker γ := by
  induction h with
  | @move F ρ g h => exact absurd hγ (notMem_empty _)
  | @handle F ρ c K e ρ' x hK hρ he hx ih =>
    by_cases h : γ.range = K.curve.range
    · exact hρ.bounds.of_range_eq h.symm
    · have h1 := hc.subset_compl hK ⟨hγ, h⟩
      obtain ⟨γ', -, hγ'⟩ := K.cap.exists_curve_toFun γ h1
      exact (hρ.bounds_iff (disjoint_left.2 h1) hγ'.symm).1
        (ih (hc.after hK) ⟨_, ⟨hγ, h⟩, hγ'.symm⟩)

/-- **Isotopies and slides.** A composite of births along a system of circles is along every system
to which a move leads. -/
theorem IsAlong.of_move (hT : T.Commutes) (hB : T.BirthsAgree) (hP : T.upper P = (κ.comp ι).ker)
    {a b : Fin n → SimpleClosedCurve (𝓡 2) F} (hab : IsSystemMove a b)
    (h : IsAlong ι κ P ρ (circleSet a) x) : IsAlong ι κ P ρ (circleSet b) x := by
  have hc := hab.left.isCircleSystem
  rcases hab.move with ⟨g, hg, hgab⟩ | ⟨i, j, hij, hl, hK⟩
  · have h1 := h.map hc g (ρ₂ := ρ) (by rw [Diffeo.loops_of_isTrivial hg, MonoidHom.comp_id])
    rw [move_of_isTrivial hg] at h1
    have h2 : (g '' ·) '' circleSet a = circleSet b :=
      (range_comp (g '' ·) fun i => (a i).range).symm.trans (congrArg range (funext hgab))
    exact h2 ▸ h1
  · obtain ⟨K, hKi⟩ := hc.exists_cut ⟨i, rfl⟩
    obtain ⟨k, hk, hkj, hkl⟩ := hK K hKi
    have hKa : K.curve.range ∈ circleSet a := ⟨i, hKi.symm⟩
    have hKb : K.curve.range ∈ circleSet b := ⟨i, (hl i hij).trans hKi.symm⟩
    obtain ⟨ρ', hρ⟩ := K.exists_lifts (h.bounds hc hKa)
    obtain ⟨e, y, he, hy, rfl⟩ := h.exists_handle hT hB hP hc hKa hρ
    have h1 := hy.map (hc.after hKa) k (ρ₂ := ρ')
      (by rw [Diffeo.loops_of_isTrivial hk, MonoidHom.comp_id])
    rw [move_of_isTrivial hk] at h1
    have h2 : (k '' ·) '' K.after (circleSet a) = K.after (circleSet b) := by
      rw [hab.left.after_eq hKi, hab.right.after_eq (hKi.trans (hl i hij).symm)]
      refine (image_image _ _ _).trans (image_congr fun l hli => ?_)
      by_cases hlj : l = j
      · exact hlj ▸ hkj
      · rw [hl l hlj]
        exact (image_image _ _ _).trans (image_congr fun x hx => hkl l hli hlj x hx)
    exact .handle K e hKb hρ he (h2 ▸ h1)

end BendTheory.Arrow

end FurtherProofs.FloerNaturality

end
