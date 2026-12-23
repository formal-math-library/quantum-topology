import Canon.Lemmas.InfinityCat.CatLimits.ConeSpaceCylinder

/-!
# Cylinders over a product with a shape are glued from simplices

A map out of `(W ⊗ L) ⊗ Δ[1]`, for a lifted simplicial set `L`, is the same as a compatible
family of maps out of the products with the simplices of `L`.

## Main results

* `SSet.exists_cylinder_glue`, `SSet.cylinder_hom_ext_simplices`,
  `SSet.product_hom_ext_simplices`.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet

variable {W Y : SSet.{max u v}} {L : SSet.{v}}

/-- The top simplex of a lifted standard simplex. -/
abbrev topSimplex (n : ℕ) : (SSet.uliftFunctor.{max u v, v}.obj (Δ[n] : SSet.{v})) _⦋n⦌ :=
  ULift.up (stdSimplex.objEquiv.symm (𝟙 _))

/-- A compatible family of cylinders over the simplices of a shape has a common extension. -/
theorem exists_cylinder_glue
    (c : ∀ n : ℕ, (Δ[n] ⟶ L) → ((W ⊗ SSet.uliftFunctor.{max u v, v}.obj Δ[n]) ⊗ Δ[1] ⟶ Y))
    (hc : ∀ (m n : ℕ) (θ : (Δ[m] : SSet.{v}) ⟶ Δ[n]) (t : Δ[n] ⟶ L),
      c m (θ ≫ t) = (W ◁ SSet.uliftFunctor.{max u v, v}.map θ) ▷ Δ[1] ≫ c n t) :
    ∃ H : (W ⊗ SSet.uliftFunctor.{max u v, v}.obj L) ⊗ Δ[1] ⟶ Y,
      ∀ (n : ℕ) (t : Δ[n] ⟶ L),
        (W ◁ SSet.uliftFunctor.{max u v, v}.map t) ▷ Δ[1] ≫ H = c n t := by
  have hc' (m n : ℕ) (θ : (Δ[m] : SSet.{v}) ⟶ Δ[n]) (t : Δ[n] ⟶ L) (w : W _⦋m⦌)
      (τ : (Δ[1] : SSet.{max u v}) _⦋m⦌) :
      (c m (θ ≫ t)).app _ ((w, topSimplex.{v, u} m), τ) =
        (c n t).app _ ((w, ULift.up (θ.app _ (topSimplex.{v, u} m).down)), τ) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (hc m n θ t) _) _
  refine ⟨{
    app := fun m => ↾fun z =>
      (c m.unop.len (SSet.yonedaEquiv.symm z.1.2.down)).app m
        ((z.1.1, topSimplex.{v, u} m.unop.len), z.2)
    naturality := fun m m' φ => by
      ext ⟨⟨w, ⟨l⟩⟩, τ⟩
      obtain ⟨⟨m⟩⟩ := m
      obtain ⟨⟨m'⟩⟩ := m'
      obtain ⟨φ, rfl⟩ : ∃ ψ : ⦋m'⦌ ⟶ ⦋m⦌, ψ.op = φ := ⟨φ.unop, rfl⟩
      change (c m' (SSet.yonedaEquiv.symm (L.map φ.op l))).app _ _ = _
      rw [show SSet.yonedaEquiv.symm (L.map φ.op l) =
        (SSet.stdSimplex.map φ : (Δ[m'] : SSet.{v}) ⟶ Δ[m]) ≫ SSet.yonedaEquiv.symm l from
          (SSet.yonedaEquiv_symm_naturality_left φ l).symm]
      refine (hc' m' m _ _ _ _).trans ?_
      refine Eq.trans ?_ (ConcreteCategory.congr_hom
        ((c m (SSet.yonedaEquiv.symm l)).naturality φ.op) ⟨⟨w, topSimplex.{v, u} m⟩, τ⟩)
      rfl }, fun n t => ?_⟩
  ext m ⟨⟨w, ⟨a⟩⟩, τ⟩
  obtain ⟨⟨m⟩⟩ := m
  change (c m (SSet.yonedaEquiv.symm (t.app _ a))).app _ _ = _
  rw [show SSet.yonedaEquiv.symm (t.app _ a) = SSet.yonedaEquiv.symm a ≫ t from
    (SSet.yonedaEquiv_symm_comp a t).symm]
  refine (hc' m n _ _ _ _).trans (congrArg (fun b => (c n t).app _ ((w, ULift.up b), τ)) ?_)
  exact SSet.yonedaEquiv.apply_symm_apply a

/-- Cylinders over a shape that agree over every simplex are equal. -/
theorem cylinder_hom_ext_simplices
    {H H' : (W ⊗ SSet.uliftFunctor.{max u v, v}.obj L) ⊗ Δ[1] ⟶ Y}
    (h : ∀ (n : ℕ) (t : Δ[n] ⟶ L),
      (W ◁ SSet.uliftFunctor.{max u v, v}.map t) ▷ Δ[1] ≫ H =
        (W ◁ SSet.uliftFunctor.{max u v, v}.map t) ▷ Δ[1] ≫ H') : H = H' := by
  ext m ⟨⟨w, ⟨l⟩⟩, τ⟩
  obtain ⟨⟨m⟩⟩ := m
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (h m (SSet.yonedaEquiv.symm l))
    (op ⦋m⦌)) ⟨⟨w, topSimplex.{v, u} m⟩, τ⟩
  have hl : (SSet.yonedaEquiv.symm l : Δ[m] ⟶ L).app _ (stdSimplex.objEquiv.symm (𝟙 _)) = l :=
    SSet.yonedaEquiv.apply_symm_apply l
  refine Eq.trans (congrArg (fun b => H.app _ ((w, ULift.up b), τ)) hl.symm) (e.trans ?_)
  exact congrArg (fun b => H'.app _ ((w, ULift.up b), τ)) hl

/-- Maps out of a product with a shape that agree over every simplex are equal. -/
theorem product_hom_ext_simplices {g g' : W ⊗ SSet.uliftFunctor.{max u v, v}.obj L ⟶ Y}
    (h : ∀ (n : ℕ) (t : Δ[n] ⟶ L), W ◁ SSet.uliftFunctor.{max u v, v}.map t ≫ g =
      W ◁ SSet.uliftFunctor.{max u v, v}.map t ≫ g') : g = g' := by
  have h' : fst _ (Δ[1] : SSet.{max u v}) ≫ g = fst _ _ ≫ g' :=
    cylinder_hom_ext_simplices fun n t => by
      rw [whiskerRight_fst_assoc, whiskerRight_fst_assoc, h]
  simpa using congrArg (ι₀ ≫ ·) h'

end SSet
