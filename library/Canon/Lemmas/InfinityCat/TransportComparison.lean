import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.CoCartesianTransportRel
import Canon.Lemmas.InfinityCat.ConeExtension

/-!
# Transports with the same start differ by an invertible transformation

Two coCartesian transports of one map along one edge of the base are joined by a coCartesian
transport of the constant transformation, and the end of the latter is an invertible
transformation in the fibre over the target (Lurie, *Higher topos theory*, Proposition 3.1.1.6).
Everything is relative to a simplicial subset on which the comparison is given.

## Main results

* `InfinityCat.exists_transport_comparison`
* `InfinityCat.isInvertibleTransformation_of_transport`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {X K S : SSet.{u}} {p : X ⟶ S}

/-- The inclusion of an end of a cylinder written with the interval first. -/
noncomputable abbrev intervalEnd (i : Fin 2) (T : SSet.{u}) : T ⟶ Δ[1] ⊗ T :=
  lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 T)

/-- **Two transports with the same start are compared**, relative to a simplicial subset. -/
theorem exists_transport_comparison (hp : IsCoCartesianFibration p) (S₀ : K.Subcomplex)
    (f : Δ[1] ⟶ S) (G₁ G₂ : Δ[1] ⊗ K ⟶ X) (h₁ : G₁ ≫ p = fst _ _ ≫ f)
    (h₂ : G₂ ≫ p = fst _ _ ≫ f) (h₀ : intervalEnd 0 K ≫ G₁ = intervalEnd 0 K ≫ G₂)
    (e₁ : ∀ k : K _⦋0⦌, IsCoCartesianEdge p (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const k) ≫ G₁)))
    (e₂ : ∀ k : K _⦋0⦌, IsCoCartesianEdge p (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const k) ≫ G₂)))
    (GS : Δ[1] ⊗ ((S₀ : SSet.{u}) ⊗ Δ[1]) ⟶ X) (hS : GS ≫ p = fst _ _ ≫ f)
    (hS₀ : intervalEnd 0 _ ≫ GS = fst _ _ ≫ S₀.ι ≫ intervalEnd 0 K ≫ G₁)
    (hS₁ : ∀ d r (y : (S₀ : SSet.{u}).obj d),
      GS.app d (r, (y, endSimplex d 0)) = G₁.app d (r, y.1))
    (hS₂ : ∀ d r (y : (S₀ : SSet.{u}).obj d),
      GS.app d (r, (y, endSimplex d 1)) = G₂.app d (r, y.1)) :
    ∃ l : Δ[1] ⊗ (K ⊗ Δ[1]) ⟶ X, l ≫ p = fst _ _ ≫ f ∧
      intervalEnd 0 _ ≫ l = fst _ _ ≫ intervalEnd 0 K ≫ G₁ ∧
      Δ[1] ◁ ι₀ ≫ l = G₁ ∧ Δ[1] ◁ ι₁ ≫ l = G₂ ∧ Δ[1] ◁ (S₀.ι ▷ Δ[1]) ≫ l = GS ∧
      ∀ k : (K ⊗ Δ[1] : SSet.{u}) _⦋0⦌,
        IsCoCartesianEdge p (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const k) ≫ l)) := by
  obtain ⟨g, hg₁, hg₂, hgS⟩ := exists_homotopyOnEnds S₀ GS G₁ G₂ hS₁ hS₂
  have hcases : ∀ {d} (y : (cylinderRim S₀ : SSet.{u}).obj d),
      (∃ (b : K.obj d) (i : Fin 2), y = ⟨(b, endSimplex d i), end_mem_cylinderRim S₀ d b i⟩) ∨
        ∃ (b : (S₀ : SSet.{u}).obj d) (r : (Δ[1] : SSet.{u}).obj d),
          y = ⟨(b.1, r), mem_cylinderRim S₀ b.2 r⟩ := fun {d} y => by
    rcases (Subcomplex.mem_unionProd_iff _ _ y.1).1 y.2 with h | h
    · obtain ⟨i, hi⟩ := exists_eq_endSimplex_of_mem_boundary h
      exact Or.inl ⟨y.1.1, i, Subtype.ext (Prod.ext rfl hi)⟩
    · exact Or.inr ⟨⟨y.1.1, h⟩, y.1.2, rfl⟩
  obtain ⟨l, hlp, hlg, hl₀, hle⟩ := hp.exists_transport_of_mono (cylinderRim S₀).ι
    (fst K Δ[1] ≫ intervalEnd 0 K ≫ G₁) (fst _ _ ≫ f) g
    (by
      simp only [Category.assoc, lift_fst_assoc, h₁, comp_const, const_comp])
    (by
      ext d ⟨r, y⟩
      rcases hcases y with ⟨b, i, rfl⟩ | ⟨b, θ, rfl⟩
      · fin_cases i
        · exact (congrArg (p.app d) (hg₁ d r b)).trans
            (congrArg (fun φ : Δ[1] ⊗ K ⟶ S => φ.app d (r, b)) h₁)
        · exact (congrArg (p.app d) (hg₂ d r b)).trans
            (congrArg (fun φ : Δ[1] ⊗ K ⟶ S => φ.app d (r, b)) h₂)
      · exact (congrArg (p.app d) (hgS d r b θ)).trans
          (congrArg (fun φ : Δ[1] ⊗ ((S₀ : SSet.{u}) ⊗ Δ[1]) ⟶ S => φ.app d (r, (b, θ))) hS))
    (by
      ext d y
      rcases hcases y with ⟨b, i, rfl⟩ | ⟨b, θ, rfl⟩
      · fin_cases i
        · exact hg₁ d _ b
        · exact (hg₂ d _ b).trans (congrArg (fun φ : K ⟶ X => φ.app d b) h₀).symm
      · exact (hgS d _ b θ).trans
          (congrArg (fun φ : (S₀ : SSet.{u}) ⊗ Δ[1] ⟶ X => φ.app d (b, θ)) hS₀))
    (fun k => by
      obtain ⟨⟨b, θ⟩, hk⟩ := k
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective θ
      fin_cases i
      · convert e₁ b using 2
        ext d r
        exact Eq.trans (congrArg (fun w => g.app d (r, w))
          (Subtype.ext (Prod.ext rfl (stdSimplex.ext _ _ fun _ => rfl))))
            (hg₁ d r ((const b : (Δ[1] : SSet.{u}) ⟶ K).app d r))
      · convert e₂ b using 2
        ext d r
        exact Eq.trans (congrArg (fun w => g.app d (r, w))
          (Subtype.ext (Prod.ext rfl (stdSimplex.ext _ _ fun _ => rfl))))
            (hg₂ d r ((const b : (Δ[1] : SSet.{u}) ⟶ K).app d r)))
  have hl : ∀ d r (y : (cylinderRim S₀ : SSet.{u}).obj d), l.app d (r, y.1) = g.app d (r, y) :=
    fun d r y => congrArg (fun φ : Δ[1] ⊗ (cylinderRim S₀ : SSet.{u}) ⟶ X => φ.app d (r, y)) hlg
  refine ⟨l, hlp, hl₀, ?_, ?_, ?_, hle⟩
  · ext d ⟨r, b⟩
    exact (hl d r ⟨_, end_mem_cylinderRim S₀ d b 0⟩).trans (hg₁ d r b)
  · ext d ⟨r, b⟩
    exact (hl d r ⟨_, end_mem_cylinderRim S₀ d b 1⟩).trans (hg₂ d r b)
  · ext d ⟨r, ⟨b, θ⟩⟩
    exact (hl d r ⟨_, mem_cylinderRim S₀ b.2 θ⟩).trans (hgS d r b θ)

/-- **The end of a transported constant transformation is invertible** in the fibre. -/
theorem isInvertibleTransformation_of_transport [Quasicategory S] (hp : InnerFibration p)
    {t : S _⦋0⦌}
    (l : Δ[1] ⊗ (K ⊗ Δ[1]) ⟶ X) (g : K ⟶ X) (hl₀ : intervalEnd 0 _ ≫ l = fst _ _ ≫ g)
    (hle : ∀ k : (K ⊗ Δ[1] : SSet.{u}) _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const k) ≫ l)))
    (M : K ⊗ Δ[1] ⟶ (fibre p t : SSet.{u})) (hM : M ≫ (fibre p t).ι = intervalEnd 1 _ ≫ l) :
    IsInvertibleTransformation M := by
  intro k
  -- the triangles of the square over `k`
  let sq (r θ : Fin 3 →o Fin 2) : X _⦋2⦌ := l.app _
    ((stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk r),
      ((const k : (Δ[2] : SSet.{u}) ⟶ K).app _ (stdSimplex.objEquiv.symm (𝟙 _)),
        stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk θ))))
  let rUp : Fin 3 →o Fin 2 := ⟨![0, 0, 1], by decide⟩
  let rLow : Fin 3 →o Fin 2 := ⟨![0, 1, 1], by decide⟩
  let t₁ := sq rUp rLow
  let t₂ := sq rLow rUp
  have face : ∀ (r θ : Fin 3 →o Fin 2) (i : Fin 3) (a : (Δ[1] : SSet.{u}) _⦋1⦌)
      (b : (Δ[1] : SSet.{u}) _⦋1⦌), (∀ j, stdSimplex.asOrderHom a j = r (Fin.succAbove i j)) →
      (∀ j, stdSimplex.asOrderHom b j = θ (Fin.succAbove i j)) →
      X.δ i (sq r θ) = l.app _ ((a, ((const k : (Δ[1] : SSet.{u}) ⟶ K).app _
        (stdSimplex.objEquiv.symm (𝟙 _)), b))) := fun r θ i a b ha hb => by
    refine (SSet.δ_naturality_apply l i _).symm.trans (congrArg (l.app _) ?_)
    refine Prod.ext (stdSimplex.ext _ _ fun j => (ha j).symm)
      (Prod.ext ?_ (stdSimplex.ext _ _ fun j => (hb j).symm))
    change K.map _ (K.map _ k) = K.map _ k
    rw [← Functor.map_comp_apply, ← op_comp]
    exact congrArg (fun ψ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => K.map ψ.op k)
      (SimplexCategory.eq_const_to_zero _)
  have hedge : ∀ (i : Fin 2) (a b : (Δ[1] : SSet.{u}) _⦋1⦌), (∀ j, stdSimplex.asOrderHom a j = j) →
      (∀ j, stdSimplex.asOrderHom b j = i) → IsCoCartesianEdge p (l.app _ ((a,
        ((const k : (Δ[1] : SSet.{u}) ⟶ K).app _ (stdSimplex.objEquiv.symm (𝟙 _)), b)))) :=
    fun i a b ha hb => by
    convert hle (k, stdSimplex.obj₀Equiv.symm i) using 1
    exact congrArg (l.app _) (Prod.ext (stdSimplex.ext _ _ fun j => ha j)
      (Prod.ext rfl (stdSimplex.ext _ _ fun j => hb j)))
  -- the diagonal
  have hdiag : IsCoCartesianEdge p (X.δ 1 t₁) := by
    refine IsCoCartesianEdge.long_of_triangle hp t₁ ?_ ?_
    · have hd₂ : X.δ 2 t₁ = X.σ 0 (g.app _ k) := ?_
      · rw [hd₂]
        exact isCoCartesianEdge_σ hp _
      rw [face rUp rLow 2 (endSimplex _ 0) (stdSimplex.objEquiv.symm (𝟙 _))
        (fun j => by fin_cases j <;> rfl) (fun j => by fin_cases j <;> rfl)]
      refine (congrArg (fun φ : K ⊗ Δ[1] ⟶ X => φ.app _
        (((const k : (Δ[1] : SSet.{u}) ⟶ K).app _ (stdSimplex.objEquiv.symm (𝟙 _)),
          stdSimplex.objEquiv.symm (𝟙 _)))) hl₀).trans ?_
      refine (NatTrans.naturality_apply g _ k).trans ?_
      exact congrArg (fun ψ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => X.map ψ.op (g.app _ k))
        (SimplexCategory.eq_const_to_zero (SimplexCategory.σ 0)).symm
    · rw [face rUp rLow 0 (stdSimplex.objEquiv.symm (𝟙 _)) (endSimplex _ 1)
        (fun j => by fin_cases j <;> rfl) (fun j => by fin_cases j <;> rfl)]
      exact hedge 1 _ _ (fun _ => rfl) (fun _ => rfl)
  have hside : IsCoCartesianEdge p (X.δ 0 t₂) := by
    refine IsCoCartesianEdge.second_of_triangle hp t₂ ?_ ?_
    · rw [face rLow rUp 2 (stdSimplex.objEquiv.symm (𝟙 _)) (endSimplex _ 0)
        (fun j => by fin_cases j <;> rfl) (fun j => by fin_cases j <;> rfl)]
      exact hedge 0 _ _ (fun _ => rfl) (fun _ => rfl)
    · rw [face rLow rUp 1 (stdSimplex.objEquiv.symm (𝟙 _)) (stdSimplex.objEquiv.symm (𝟙 _))
        (fun j => by fin_cases j <;> rfl) (fun j => by fin_cases j <;> rfl)]
      rwa [face rUp rLow 1 (stdSimplex.objEquiv.symm (𝟙 _)) (stdSimplex.objEquiv.symm (𝟙 _))
        (fun j => by fin_cases j <;> rfl) (fun j => by fin_cases j <;> rfl)] at hdiag
  let e : (fibre p t : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ M)
  have he : e.1 = X.δ 0 t₂ := by
    rw [face rLow rUp 0 (endSimplex _ 1) (stdSimplex.objEquiv.symm (𝟙 _))
      (fun j => by fin_cases j <;> rfl) (fun j => by fin_cases j <;> rfl)]
    exact congrArg (fun φ : K ⊗ Δ[1] ⟶ X => φ.app _
      (((const k : (Δ[1] : SSet.{u}) ⟶ K).app _ (stdSimplex.objEquiv.symm (𝟙 _)),
        stdSimplex.objEquiv.symm (𝟙 _)))) hM
  have := hp
  obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre (Edge.mk' e)
    (show IsCoCartesianEdge p e.1 by rw [he]; exact hside)
  exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

end InfinityCat
