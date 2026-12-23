/-
The phases by which the pentagons of flux sectors fail.
-/
import Canon.Lemmas.FurtherTheory.FourthInvariant.AutSectors
import Canon.Lemmas.FurtherTheory.FourthInvariant.PullbackFunctoriality
import Canon.Lemmas.FurtherTheory.FourthInvariant.SimplexCocycle
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ObstructionLift
import Canon.Lemmas.TensorCat.Picard.InvertibleModuleBimodule

/-!
# The cocycle of pentagon phases

Choose flux sectors of all braided autoequivalences, identifications of their products and
associativity isomorphisms.

* `FurtherTheory.FourthInvariant.AutSectors.exists_cocycle`: on the 4-simplices the pentagons fail
  by a cocycle of phases.
* `FurtherTheory.FourthInvariant.AutSectors.mk_eq_mk`: its class does not depend on the choices.
* `FurtherTheory.FourthInvariant.AutSectors.isFourthObstruction`: along a monoidal functor from a
  group it pulls back to that functor's fourth obstruction.
-/

noncomputable section

namespace FurtherTheory.FourthInvariant

open TensorCat CategoryTheory MonoidalCategory IsCategoricalGroup

universe w t

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier]

namespace AutSectors

variable {S S' : AutSectors C} {t : S.Identifications} {t' : S'.Identifications}
  (a : t.Associators) (a' : t'.Associators)

/-- Flux sectors are invertible bimodule categories. -/
theorem isInvertible_revBimod (S : AutSectors C) (F : BraidedAutGroupoid k C.carrier) :
    (S.module F).revBimod.IsInvertible :=
  @SemisimpleModuleCat.IsInvertible.toBimod k _ _ _ C (reverseBraiding C.carrier) _ (S.module F)
    (hasTrivialMugerCenter_reverseBraiding S.isNondegenerate.2) (S.isInvertible F)

/-- The pentagon on a 4-simplex fails by exactly one phase. -/
theorem existsUnique_phase (x : Simplex (BraidedAutGroupoid k C.carrier) (Fin 5)) :
    ∃! z, IsPhase a x z := by
  have : Simple (𝟙_ C.carrier) := IsFusion.simple_unit k C.carrier
  have h₁ : (0 : Fin 5) ≤ 1 := by decide
  have h₂ : (1 : Fin 5) ≤ 2 := by decide
  have h₃ : (2 : Fin 5) ≤ 3 := by decide
  have h₄ : (3 : Fin 5) ≤ 4 := by decide
  obtain ⟨z, hz, hu⟩ := existsUnique_pentagon_scalar (S.isInvertible_revBimod _)
    (a _ _ _ _ (x.triangle_assoc (h₁.trans h₂) h₃ h₄))
    (a _ _ _ _ (x.triangle_assoc h₁ h₂ (h₃.trans h₄))) (a _ _ _ _ (x.triangle_assoc h₁ h₂ h₃))
    (a _ _ _ _ (x.triangle_assoc h₁ (h₂.trans h₃) h₄)) (a _ _ _ _ (x.triangle_assoc h₂ h₃ h₄))
  exact ⟨z, fun _ _ _ _ => hz, fun z' hz' => hu z' (hz' h₁ h₂ h₃ h₄)⟩

/-- **The phases are a cocycle.** -/
theorem exists_cocycle : ∃ c : (coboundary (BraidedAutGroupoid k C.carrier) (Additive kˣ) 4).ker,
    ∀ x, IsPhase a x (Additive.toMul (c.1 x)) := by
  have : Simple (𝟙_ C.carrier) := IsFusion.simple_unit k C.carrier
  choose z hz using fun x => (existsUnique_phase a x).exists
  refine ⟨⟨fun x => Additive.ofMul (z x),
    mem_ker_coboundary_four fun x {_ _ _ _ _ _} h₁ h₂ h₃ h₄ h₅ => ?_⟩, hz⟩
  have hz' : IsOrderPentagonScalar (M := fun {i j} p => (S.module (x.edge i j p)).revBimod)
      (fun p q => t.1 (x.triangle p q)) (fun p q r => a _ _ _ _ (x.triangle_assoc p q r))
      (fun p q r s => z (pentatope x p q r s)) := fun p q r s b₁ b₂ b₃ b₄ => by
    have h := hz (pentatope x p q r s) (by decide) (by decide) (by decide) (by decide)
    exact h b₁ b₂ b₃ b₄
  exact congrArg Additive.ofMul (hz'.cocycle (fun p => S.isInvertible_revBimod _) h₁ h₂ h₃ h₄ h₅)

variable {a a'}

/-- **The classes of the cocycles agree**, whatever flux sectors, identifications and associativity
isomorphisms are chosen. -/
theorem mk_eq_mk {c c' : (coboundary (BraidedAutGroupoid k C.carrier) (Additive kˣ) 4).ker}
    (hc : ∀ x, IsPhase a x (Additive.toMul (c.1 x)))
    (hc' : ∀ x, IsPhase a' x (Additive.toMul (c'.1 x))) :
    classifyingCohomology.mk c = classifyingCohomology.mk c' := by
  have : Simple (𝟙_ C.carrier) := IsFusion.simple_unit k C.carrier
  obtain ⟨Φ, hΦ, hind⟩ := t.exists_equivalence_isInduced t'
  have hθ : ∀ {F F' F'' : BraidedAutGroupoid k C.carrier} (e : F ⊗ F' ⟶ F''), ∃ θ,
      (t.1 e).IsInducedIso (t'.1 e) (Φ F) (Φ F') (Φ F'') θ := fun e => hind e
  choose θ hθ using @hθ
  choose b hb using fun x : Simplex (BraidedAutGroupoid k C.carrier) (Fin 4) =>
    BimodClass.AssocIso.exists_change_scalar_of_isEquivalence (hΦ _) (S.isInvertible_revBimod _)
      (a _ _ _ _ (x.triangle_assoc (by decide : (0 : Fin 4) ≤ 1) (by decide : (1 : Fin 4) ≤ 2)
        (by decide : (2 : Fin 4) ≤ 3)))
      (a' _ _ _ _ (x.triangle_assoc (by decide : (0 : Fin 4) ≤ 1) (by decide : (1 : Fin 4) ≤ 2)
        (by decide : (2 : Fin 4) ≤ 3))) _ (hθ _) _ (hθ _) _ (hθ _) _ (hθ _)
  refine QuotientAddGroup.eq.2 (AddSubgroup.mem_addSubgroupOf.2 ?_)
  refine AddMonoidHom.mem_range.2 ⟨fun x => Additive.ofMul (b x), funext fun x => ?_⟩
  have hz := hc x (by decide) (by decide) (by decide) (by decide)
  have hz' := hc' x (by decide) (by decide) (by decide) (by decide)
  have key := eq_mul_differential_order
    (M := fun {i j} p => (S.module (Simplex.edge x i j p)).revBimod)
    (M' := fun {i j} p => (S'.module (Simplex.edge x i j p)).revBimod)
    (t := fun p q => t.1 (Simplex.triangle x p q))
    (t' := fun p q => t'.1 (Simplex.triangle x p q))
    (a := fun p q r => a _ _ _ _ (Simplex.triangle_assoc x p q r))
    (a' := fun p q r => a' _ _ _ _ (Simplex.triangle_assoc x p q r))
    (fun p => S.isInvertible_revBimod _)
    (fun p => Φ _) (fun p => hΦ _) (fun p q => θ (Simplex.triangle x p q))
    (fun p q => hθ (Simplex.triangle x p q)) (fun p q r => b (tetrahedron x p q r))
    (fun p q r u v m => hb (tetrahedron x p q r) u v m)
    (i₀ := (0 : Fin 5)) (i₁ := 1) (i₂ := 2) (i₃ := 3) (i₄ := 4)
    (by decide) (by decide) (by decide) (by decide) (z := Additive.toMul (c.1 x))
    (z' := Additive.toMul (c'.1 x)) hz hz'
  have key' := congrArg Additive.ofMul key
  simp only [ofMul_mul, ofMul_toMul] at key'
  rw [← sub_eq_zero] at key'
  refine (coboundary_three_apply _ x).trans ?_
  change _ = -c.1 x + c'.1 x
  rw [← sub_eq_zero, ← neg_eq_zero, ← key']
  abel

variable {G : Type (max w t)} [Group G]

omit [IsAlgClosed k] [CharZero k] in
/-- The pentagons along a monoidal functor from a group fail by the phases at the images of its
simplices. -/
theorem pentagon_lift (L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier))
    (D : Fin 5 → Fin 5 → G) (hD : ∀ i j l, D i j * D j l = D i l) {z : kˣ}
    (hz : IsPhase a (Simplex.ofEdges L D hD) z)
    {g h l n gh hl ln ghl hln m : G} (p₁ : g * h = gh) (p₂ : h * l = hl) (p₃ : l * n = ln)
    (p₄ : gh * l = ghl) (p₅ : g * hl = ghl) (p₆ : hl * n = hln) (p₇ : h * ln = hln)
    (p₈ : ghl * n = m) (p₉ : gh * ln = m) (p₁₀ : g * hln = m)
    (e₀₁ : D 0 1 = g) (e₁₂ : D 1 2 = h) (e₂₃ : D 2 3 = l) (e₃₄ : D 3 4 = n)
    (b₁ : (S.module (L.obj ⟨g⟩)).revBimod.carrier) (b₂ : (S.module (L.obj ⟨h⟩)).revBimod.carrier)
    (b₃ : (S.module (L.obj ⟨l⟩)).revBimod.carrier) (b₄ : (S.module (L.obj ⟨n⟩)).revBimod.carrier) :
    let t' := fun {g h m : G} (p : g * h = m) => t.1 (compTo (functorFamily L) p)
    let a' := fun {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m)
      (q' : g * hl = m) => a (compTo (functorFamily L) p) (compTo (functorFamily L) q)
        (compTo (functorFamily L) p') (compTo (functorFamily L) q')
        (compTo_assoc _ (discrepancy_functorFamily L) p q p' q').symm
    ((a' p₄ p₃ p₈ p₉).iso (((t' p₁).functor.functor.obj b₁).obj b₂) b₃ b₄).hom ≫
        ((a' p₁ p₇ p₉ p₁₀).iso b₁ b₂ (((t' p₃).functor.functor.obj b₃).obj b₄)).hom =
      (z : k) •
        (((t' p₈).functor.functor.map ((a' p₁ p₂ p₄ p₅).iso b₁ b₂ b₃).hom).app b₄ ≫
          ((a' p₅ p₆ p₈ p₁₀).iso b₁ (((t' p₂).functor.functor.obj b₂).obj b₃) b₄).hom ≫
            ((t' p₁₀).functor.functor.obj b₁).map ((a' p₂ p₃ p₆ p₇).iso b₂ b₃ b₄).hom) := by
  subst e₀₁ e₁₂ e₂₃ e₃₄
  have e₀₂ : gh = D 0 2 := p₁.symm.trans (hD _ _ _)
  have e₁₃ : hl = D 1 3 := p₂.symm.trans (hD _ _ _)
  have e₂₄ : ln = D 2 4 := p₃.symm.trans (hD _ _ _)
  subst e₀₂ e₁₃ e₂₄
  have e₀₃ : ghl = D 0 3 := p₄.symm.trans (hD _ _ _)
  have e₁₄ : hln = D 1 4 := p₆.symm.trans (hD _ _ _)
  subst e₀₃ e₁₄
  have e₀₄ : m = D 0 4 := p₈.symm.trans (hD _ _ _)
  subst e₀₄
  exact hz (by decide) (by decide) (by decide) (by decide) b₁ b₂ b₃ b₄

omit [IsAlgClosed k] [CharZero k] in
/-- **The class of the phases pulls back to the fourth obstruction** of a monoidal functor from a
group. -/
theorem isFourthObstruction {c : (coboundary (BraidedAutGroupoid k C.carrier) (Additive kˣ) 4).ker}
    (hc : ∀ x, IsPhase a x (Additive.toMul (c.1 x)))
    (L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)) :
    IsFourthObstruction.{w, w, w + 1, t} L
      (kInvariantPullback.{w, w, w + 1, t} L (classifyingCohomology.mk c)) := by
  refine ⟨Identifications.lift _ L, fun p q p' q' => a (compTo (functorFamily L) p)
      (compTo (functorFamily L) q) (compTo (functorFamily L) p') (compTo (functorFamily L) q')
      (compTo_assoc _ (discrepancy_functorFamily L) p q p' q').symm, _, rfl,
    fun {g h l n gh hl ln ghl hln m} p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ b₁ b₂ b₃ b₄ => ?_⟩
  rw [groupCohomology.iCocycles_mk]
  exact pentagon_lift L _ _
    ((congrArg (IsPhase a · _) (Simplex.map_discreteSimplex L _)).mp (hc _))
    p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀
    (Fin.partialProd_right_inv _ 0) (Fin.partialProd_right_inv _ 1)
    (Fin.partialProd_right_inv _ 2) (Fin.partialProd_right_inv _ 3) b₁ b₂ b₃ b₄

end AutSectors

end FurtherTheory.FourthInvariant

end
