import Canon.Lemmas.InfinityCat.KanExtension.InitialSection
import Canon.Lemmas.InfinityCat.KanExtension.RestrictionOver

/-!
# Left Kan extensions are initial over restriction, over a varying base

Let `q : X ⟶ S` be an inner fibration and `Y` a class of objects of a category `Q`.  A boundary of
maps on the nerve of `Q`, over a family of maps to `S`, fills with a given filling of its
restriction to the chains in `Y` as soon as its first vertex has colimit cones over `q` at the
objects outside `Y` (Lurie, *Higher topos theory*, Proposition 4.3.2.15).

## Main results

* `InfinityCat.KanExtension.exists_extension_over_of_isColimitOver`
* `InfinityCat.KanExtension.isInitialOver_restrictOver_of_isColimitOver`
-/

universe v u

open CategoryTheory Simplicial SSet Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat.KanExtension

variable {Q : Type (max u v)} [Category.{v} Q] (Y : Q → Prop) {X S : SSet.{max u v}} {q : X ⟶ S}

/-- **A left Kan extension is initial over restriction**: a boundary that starts at a map with
colimit cones at the objects outside `Y` fills, over a given family of maps to the base, with the
given filling on the chains in `Y`. -/
theorem exists_extension_over_of_isColimitOver [InnerFibration q] {k : ℕ}
    (v : nerve Q ⊗ Δ[k + 1] ⟶ S) (P : nerve Q ⊗ (∂Δ[k + 1] : SSet.{max u v}) ⟶ X)
    (B : (chainsIn (fun b : Qᵒᵖ ↦ Y b.unop) : SSet.{max u v}) ⊗ Δ[k + 1] ⟶ X)
    (hP : P ≫ q = _ ◁ ∂Δ[k + 1].ι ≫ v) (hB : B ≫ q = (chainsIn _).ι ▷ _ ≫ v)
    (hcompat : (chainsIn _).ι ▷ _ ≫ P = _ ◁ ∂Δ[k + 1].ι ≫ B)
    (hcolim : ∀ b, ¬ Y b → NerveCone.IsColimitOver q (nerveMap (cone Y (ComposableArrows.mk₀ b)) ≫
      lift (𝟙 (nerve Q)) (const (boundaryVertex k 0)) ≫ P)) :
    ∃ G : nerve Q ⊗ Δ[k + 1] ⟶ X, nerve Q ◁ ∂Δ[k + 1].ι ≫ G = P ∧
      (chainsIn _).ι ▷ Δ[k + 1] ≫ G = B ∧ G ≫ q = v := by
  let Y' : Qᵒᵖ → Prop := fun b ↦ Y b.unop
  let G₀ : nerve Q ⟶ X := lift (𝟙 _) (const (boundaryVertex k 0)) ≫ P
  let v' : nerve (Q × Fin (k + 1 + 1)) ⟶ S := timesSplit Q (k + 1) ≫ v
  have hc : ∀ d (y : (chainsIn Y' : SSet.{max u v}).obj d)
      (s : (∂Δ[k + 1] : SSet.{max u v}).obj d), P.app d (y.1, s) = B.app d (y, s.1) :=
    fun d y s ↦ congrArg (fun φ ↦ φ.app d (y, s)) hcompat
  obtain ⟨f, hvalP, hvalB⟩ := exists_glue_boundaryPart (Y := Y') P B hc
  have hfq : f ≫ q = (boundaryPart Y' (k + 1)).ι ≫ v' := by
    ext d x
    change q.app d (f.app d x) = _
    by_cases h : ((timesSplit Q (k + 1)).app d x.1).2 ∈
        (∂Δ[k + 1] : (Δ[k + 1] : SSet.{max u v}).Subcomplex).obj d
    · rw [hvalP d x _ ⟨_, h⟩ rfl]
      exact congrArg (fun φ ↦ φ.app d (((timesSplit Q (k + 1)).app d x.1).1,
        (⟨_, h⟩ : (∂Δ[k + 1] : SSet.{max u v}).obj d))) hP
    · rw [hvalB d x ⟨_, mem_chainsIn_of_boundaryPart x.1 x.2 h⟩ _ rfl]
      exact congrArg (fun φ ↦ φ.app d ((⟨_, mem_chainsIn_of_boundaryPart x.1 x.2 h⟩ :
        (chainsIn Y' : SSet.{max u v}).obj d), ((timesSplit Q (k + 1)).app d x.1).2)) hB
  obtain ⟨G, hG, hGv, -⟩ := exists_extension (q := q) (Y := Y)
    (R := missing Q (k + 1) ⊔ within Y (k + 1) ⊔ ⊥)
    (isStairClosed_sup ⊥ fun _ _ _ _ _ h ↦ h.elim) (isConeClosed_sup ⊥ fun _ _ _ h ↦ h.elim)
    (Subcomplex.homOfLE (missing_sup_within_le Y (k + 1)) ≫ f) v'
    (by rw [Category.assoc, hfq]; rfl) fun π hπ ↦ by
      let c := cone Y (ComposableArrows.mk₀ (π.obj 0).1)
      have hcF := coneFunctor_zero (Y := Y) π hπ.2
      have hmiss : ∀ d (z : (nerve Q).obj d),
          (slice Q (0 : Fin (k + 1 + 1))).app d z ∈ (boundaryPart Y' (k + 1)).obj d := fun d z ↦
        Or.inr ⟨Fin.last _, fun _ e ↦ Nat.succ_ne_zero k (congrArg Fin.val e).symm⟩
      have hval : ∀ d (z : (nerve Q).obj d),
          f.app d ⟨_, hmiss d z⟩ = G₀.app d z := fun d z ↦
        (hvalP d ⟨_, hmiss d z⟩ z
          ((const (boundaryVertex k 0) : nerve Q ⟶ (∂Δ[k + 1] : SSet.{max u v})).app d z)
          (Prod.ext rfl (stdSimplex.ext _ _ fun _ ↦ rfl)))
      refine ⟨nerveMap c ≫ G₀, ?_, hcolim _ hπ.1, fun d x hx ↦ ?_⟩
      · rw [hcF]
        ext d z
        refine (congrArg (fun φ ↦ φ.app d ((nerveMap c).app d z, (const (boundaryVertex k 0) :
          nerve Q ⟶ (∂Δ[k + 1] : SSet.{max u v})).app d ((nerveMap c).app d z))) hP).trans ?_
        exact congrArg (v.app d) (Prod.ext rfl (stdSimplex.ext _ _ fun _ ↦ rfl))
      · refine (hval d ((nerveMap c).app d x)).symm.trans (congrArg (f.app d) (Subtype.ext ?_))
        exact (congrArg (fun F : Join (Below Y (π.obj 0).1) (Fin 1) ⥤ _ ↦
          (nerveMap F).app d x) hcF).symm
  refine ⟨timesJoin Q (k + 1) ≫ G, ?_, ?_, ?_⟩
  · ext d ⟨z, s⟩
    have hs : (timesJoin Q (k + 1)).app d (z, s.1) ∈
        (missing Q (k + 1) ⊔ within Y (k + 1) ⊔ ⊥).obj d := by
      refine Or.inl (Or.inl ?_)
      obtain ⟨l, hl⟩ := not_forall.1 s.2
      exact ⟨l, fun j hj ↦ hl ⟨j, hj⟩⟩
    refine (congrArg (fun φ ↦ φ.app d ⟨_, hs⟩) hG).trans ?_
    exact hvalP d ⟨_, missing_sup_within_le Y (k + 1) d hs⟩ z s
      (congrArg (fun φ ↦ φ.app d (z, s.1)) (timesJoin_timesSplit (Q := Q) (k + 1)))
  · ext d ⟨z, s⟩
    have hz : (timesJoin Q (k + 1)).app d (z.1, s) ∈
        (missing Q (k + 1) ⊔ within Y (k + 1) ⊔ ⊥).obj d := Or.inl (Or.inr fun i ↦ z.2 i)
    refine (congrArg (fun φ ↦ φ.app d ⟨_, hz⟩) hG).trans ?_
    exact hvalB d ⟨_, missing_sup_within_le Y (k + 1) d hz⟩ z s
      (congrArg (fun φ ↦ φ.app d (z.1, s)) (timesJoin_timesSplit (Q := Q) (k + 1)))
  · rw [Category.assoc, hGv]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ v)
      (timesJoin_timesSplit (Q := Q) (k + 1))).trans (Category.id_comp v))

/-- A map with colimit cones at the objects outside `Y` is initial over its restriction. -/
theorem isInitialOver_restrictOver_of_isColimitOver [InnerFibration q] {a : nerve Q ⟶ X}
    (ha : ∀ b, ¬ Y b →
      NerveCone.IsColimitOver q (nerveMap (cone Y (ComposableArrows.mk₀ b)) ≫ a)) :
    IsInitialOver (restrictOver (chainsIn fun b : Qᵒᵖ ↦ Y b.unop).ι q) (homVertexEquiv _ X a) :=
  isInitialOver_restrictOver fun k v P B hP hB hPB hPa ↦
    exists_extension_over_of_isColimitOver Y v P B hP hB hPB fun b hb ↦ by
      rw [hPa]
      exact ha b hb

end InfinityCat.KanExtension
