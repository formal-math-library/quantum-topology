import Canon.Lemmas.Links2.Proofs.TemperleyLieb.Category
import Canon.Lemmas.TemperleyLieb.CapSpan
import Canon.Lemmas.TemperleyLieb.SimpleObject
import Canon.Other.Proofs.DiagramAlgebra.TemperleyLieb.StandardModule
import Canon.TemperleyLieb.Standard

/-!
# Standard modules of the Temperley–Lieb algebra

The proofs name a standard module by the number `m` of its defects, the official version by the
number `p` of its arcs; both divide the combinations of diagrams by those in which two defects are
joined. For `m = n - 2 p` they are the same module, by the isomorphism that keeps each diagram. For
every other number of defects the module of the proofs is zero.

## Main results

* `standardEquiv`, `standardEquiv_smul`, `standardEquiv_mk`: the isomorphism.
* `subsingleton_standardModule`: the modules of the proofs that have no official counterpart.
-/

noncomputable section

namespace Published2.Links.TemperleyLieb

open CategoryTheory Canon

universe u

variable {R : Type u} [CommRing R] (δ : R)

/-- The isomorphism of the two Temperley–Lieb algebras, as one of endomorphism rings. -/
def endEquiv (n : ℕ) : TemperleyLieb δ n ≃+* End (TemperleyLiebB.TLCat.obj R δ n) :=
  (algEquiv δ n).toRingEquiv

instance (n : ℕ) : RingHomInvPair (endEquiv δ n).toRingHom (endEquiv δ n).symm.toRingHom :=
  ⟨RingHom.ext (endEquiv δ n).symm_apply_apply, RingHom.ext (endEquiv δ n).apply_symm_apply⟩

instance (n : ℕ) : RingHomInvPair (endEquiv δ n).symm.toRingHom (endEquiv δ n).toRingHom :=
  ⟨RingHom.ext (endEquiv δ n).apply_symm_apply, RingHom.ext (endEquiv δ n).symm_apply_apply⟩

/-- The isomorphism on morphisms respects the action of the algebras by stacking on top. -/
def stackEquiv (m n : ℕ) : (TLCat.of δ m ⟶ TLCat.of δ n) ≃ₛₗ[(endEquiv δ n).toRingHom]
    (TemperleyLiebB.TLCat.obj R δ m ⟶ TemperleyLiebB.TLCat.obj R δ n) :=
  { homEquiv δ m n with map_smul' := fun x f => homEquiv_comp f x }

/-- A diagram has a bottom arc in the sense of the proofs exactly when it is not officially
monic. -/
theorem hasBottomArc_iff {m n : ℕ} (D : PlanarMatching m n) :
    D.HasBottomArc ↔ ¬(matchingEquiv m n D).IsMonic := by
  simp only [PlanarMatching.HasBottomArc, TemperleyLiebB.Diagram.IsMonic, not_forall, not_exists,
    matchingEquiv_val]
  refine exists_congr fun i => ?_
  rcases D.partner (Sum.inl i) with j | j <;> simp

/-- The combinations of diagrams that count as zero are the same in both versions. -/
theorem map_cappedSubmodule (m n : ℕ) :
    (TL.cappedSubmodule δ n m).map (stackEquiv δ m n).toLinearMap =
      TemperleyLiebB.capSubmodule R δ m n := by
  refine (Submodule.map_span _ _).trans (congrArg _ (Set.ext fun x => ⟨?_, ?_⟩))
  · rintro ⟨_, ⟨D, hD, rfl⟩, rfl⟩
    exact ⟨matchingEquiv m n D, (hasBottomArc_iff D).1 hD, homEquiv_diagram D⟩
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨D, rfl⟩ := (matchingEquiv m n).surjective d
    exact ⟨_, ⟨D, (hasBottomArc_iff D).2 hd, rfl⟩, homEquiv_diagram D⟩

/-- The standard module of the proofs with `n - 2 p` defects is the official standard module with
`p` arcs, for all numbers of strands and arcs. -/
def standardEquiv (n p : ℕ) :
    TL.StandardModule δ n (n - 2 * p) ≃+ TemperleyLiebB.StandardModule R δ n p :=
  QuotientAddGroup.congr (TL.cappedSubmodule δ n (n - 2 * p)).toAddSubgroup
    (TemperleyLiebB.capSubmodule R δ (n - 2 * p) n).toAddSubgroup
    (homEquiv δ (n - 2 * p) n).toAddEquiv
    (congrArg Submodule.toAddSubgroup (map_cappedSubmodule δ (n - 2 * p) n))

/-- The isomorphism of the standard modules respects the actions of the two Temperley–Lieb
algebras. -/
theorem standardEquiv_smul (n p : ℕ) (x : TemperleyLieb δ n)
    (v : TL.StandardModule δ n (n - 2 * p)) :
    standardEquiv δ n p (x • v) = algEquiv δ n x • standardEquiv δ n p v := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  exact congrArg (Submodule.Quotient.mk (p := TemperleyLiebB.capSubmodule R δ (n - 2 * p) n))
    (homEquiv_comp f x)

/-- The isomorphism of the standard modules sends the class of a diagram to its class. -/
theorem standardEquiv_mk (n p : ℕ) (D : PlanarMatching (n - 2 * p) n) :
    standardEquiv δ n p (TL.StandardModule.mk δ D) =
      TemperleyLiebB.StandardModule.mk (Finsupp.single (matchingEquiv _ n D) 1) :=
  congrArg (Submodule.Quotient.mk (p := TemperleyLiebB.capSubmodule R δ (n - 2 * p) n))
    (homEquiv_diagram D)

/-- The standard modules of the proofs whose number of defects is not of the form `n - 2 p` with
`2 p ≤ n` are zero. -/
theorem subsingleton_standardModule {n m : ℕ} (h : ∀ p, n ≠ m + 2 * p) :
    Subsingleton (TL.StandardModule δ n m) := by
  have hD (D : PlanarMatching m n) : D.HasBottomArc := by
    rw [hasBottomArc_iff]
    refine TemperleyLiebB.Diagram.not_isMonic_of_lt _ ?_
    by_contra hmn
    refine (TemperleyLiebB.isEmpty_diagram_of_odd fun he => ?_).false (matchingEquiv m n D)
    obtain ⟨q, hq⟩ := he
    exact h (q - m) (by omega)
  have htop : TL.cappedSubmodule δ n m = ⊤ := by
    refine (Submodule.eq_top_iff').2 fun f => ?_
    induction f using TL.hom_induction with
    | h0 => exact Submodule.zero_mem _
    | hadd f g hf hg => exact Submodule.add_mem _ hf hg
    | hsingle D a =>
      have h₁ := (TL.cappedSubmodule δ n m).smul_mem (a • (1 : TemperleyLieb δ n))
        (Submodule.subset_span ⟨D, hD D, rfl⟩)
      have h₂ : (a • (1 : TemperleyLieb δ n)) • TL.diagram δ D = a • TL.diagram δ D :=
        (Linear.comp_smul _ _ _ _ _ _).trans (congrArg (a • ·) (Category.comp_id _))
      rwa [h₂] at h₁
  exact Submodule.Quotient.subsingleton_iff.2 htop

end Published2.Links.TemperleyLieb
