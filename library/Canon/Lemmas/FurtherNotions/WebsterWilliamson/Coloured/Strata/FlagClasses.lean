import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Flags.LevelClasses
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.LevelSystems

/-!
# Maps from the sheaves on a stratum as classes with support

Let all letters of a coloured diagram have the sign `-1`. After all strands are divided, the maps
from a shift of a sheaf to the pieces of the weight filtration are classes of its inverse image. If
the square blocks have constant ranks on the support of the sheaf, then the maps for all levels of a
letter are a system of classes with support.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_classes`: maps to direct images as classes.
* `FurtherNotions.WebsterWilliamson.exists_flagClasses`: maps to the pieces as classes.
* `FurtherNotions.WebsterWilliamson.exists_isLevelSystem`: the system of classes with support.
-/

universe w

open CategoryTheory DerivedCategory WebsterWilliamson QuotientStack Web WebsterWilliamson.Schur
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open ClosedOver

section Classes

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {S T : QuotientStack k} {f : Map T S} (hf : f.IsSmooth) {P : ClosedOver S} (hP : P.IsWhole)
  (h : P.source = T) (h' : HEq P.map f) {X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}
  {i : ℤ} (c : ChernClasses.{w} k F ℓ)

include hP h h'

/-- The maps to the direct images as classes. The sources of the maps to `S` can be replaced by
equal quotient stacks. -/
theorem exists_classes : ∃ φ : Maps F ℓ (((Plus.singleFunctor _ 0).obj X)⟦i⟧) P →+
      Classes ((inverseImage hf ℤ_[ℓ]).obj X), Function.Injective φ ∧
    (∀ {χ : Character P.source} {χ' : Character T}, HEq χ χ' → ∀ e u,
      φ (mulMaps c χ e u) = (c.mul χ' ^ e) (φ u)) ∧
    ∀ {Q : ClosedOver S} (_ : Q.IsWhole) {T' : QuotientStack k} {f' : Map T' S} (hf' : f'.IsSmooth)
      (_ : Q.source = T') (_ : HEq Q.map f') {e : P.Hom Q} {g : Map T T'} (hg : g.IsSmooth)
      (_ : HEq e.toMap g) (h : f'.comp g = f),
      ∃ ψ : Maps F ℓ (((Plus.singleFunctor _ 0).obj X)⟦i⟧) Q →+
        Classes ((inverseImage hf' ℤ_[ℓ]).obj X), Function.Injective ψ ∧
          ∀ u, φ (e.pullMaps u) = Classes.pullOver @hg @hf' @hf h X (ψ u) := by
  subst h
  obtain rfl := eq_of_heq h'
  refine ⟨toClasses hP, injective_toClasses hP, fun h e u ↦ ?_,
    fun {Q} hQ {T'} {f'} hf' h₁ h₂ {e g} hg h₃ h ↦ ?_⟩
  · obtain rfl := eq_of_heq h
    exact toClasses_mulMaps hP u c _ e
  · subst h₁
    obtain rfl := eq_of_heq h₂
    obtain rfl := eq_of_heq h₃
    exact ⟨toClasses hQ, injective_toClasses hQ, toClasses_pullMaps hP hQ e⟩

end Classes

/-- The map that forgets a condition on the support. -/
def ClosedOver.fromWhole {k : Type} [CommRing k] {S : QuotientStack k} {Q : ClosedOver S}
    (hQ : ∀ (A : Type) [CommRing A] [Algebra k A] (x : Q.source.Points A), x ∈ Q.closed.1 A →
      Subsingleton A) : (whole Q.isSmooth).Hom Q :=
  wholeHom Q.isSmooth hQ (g := ⟨fun _ _ _ ↦ .id _, fun x ↦ x, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    fun _ _ ↦ rfl⟩) (fun h ↦ h) rfl

variable {N : ℕ} {W : Web N} {ι : Type} {m : ι → ℕ} {κ : ∀ t, W.Corner (m t)}
  (hκ : Function.Injective fun t ↦ W.right (κ t).vertex) {k : Type} [Field k]

variable (W k) in
theorem isWhole_flagsOver : (flagsOver W k).IsWhole :=
  isWhole_whole W.isFlag_fromFlags.isSmooth

/-- There are no conditions for the level zero. -/
theorem isWhole_kernelOver_zero : (kernelOver k hκ (-1) 0).IsWhole where
  hasFullSupport R _ _ x h := by
    refine subsingleton_of_zero_eq_one (Ideal.mem_bot.1 ((Ideal.eq_top_iff_one _).1
      (Eq.trans (.symm (Ideal.span_eq_bot.2 ?_)) h))).symm
    rintro _ ⟨_, _, ⟨t, -, -, j, hj, -⟩, -⟩
    simp [Set.indicator] at hj
  subsingleton _ _ _ _ := subsingleton_of_mem_closed hκ fun _ ↦ rfl

variable [Fintype k] {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] {ℓ : ℕ}
  [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) [IsAlgClosed F] [Finite W.Edge]
  {X : Sheaf (etaleTopology (W.stack k) F) (ModuleCat.{0} ℤ_[ℓ])} {i : ℤ}
  (hq : (W.fromFlags.map k).IsSmooth) (hp : ∀ D, ((W.fromRefined D).map k).IsSmooth)
  (hg : ∀ A, ((flagsToKernel κ A).map k).IsSmooth)

/-- The maps to the pieces as classes, where all strands are divided. -/
theorem exists_flagClasses :
    ∃ φ : Maps F ℓ (((Plus.singleFunctor _ 0).obj X)⟦i⟧) (flagsOver W k) →+
        Classes ((inverseImage hq ℤ_[ℓ]).obj X),
      (∀ (χ : Character (W.flags.stack k)) e u,
        φ (mulMaps c (P := flagsOver W k) χ e u) = (c.mul χ ^ e) (φ u)) ∧
      (∀ A u, levelClasses hκ φ A u ∈
        (pullWeb @hq (@hp (kernelColumns κ A)) (@hg A) rfl X).toAddMonoidHom.range) ∧
      Function.Injective (levelClasses hκ φ 0) := by
  have hA (A : ι → ℕ) : ((W.fromRefined (kernelColumns κ A)).map k).comp
      ((flagsToKernel κ A).map k) = W.fromFlags.map k :=
    Hom.map_comp (W.fromRefined (kernelColumns κ A)) (flagsToKernel κ A)
  have hA' (A : ι → ℕ) : pullWeb @hq (@hp (kernelColumns κ A)) (@hg A) rfl X =
      Classes.pullOver (T := (W.refined (kernelColumns κ A)).stack k) (@hg A)
        (@hp (kernelColumns κ A)) @hq (hA A) X := rfl
  obtain ⟨φ, -, h₁, h₂⟩ :=
    exists_classes @hq (X := X) (i := i) (isWhole_flagsOver W k) rfl HEq.rfl c
  refine ⟨φ, fun χ ↦ h₁ HEq.rfl, fun A u ↦ ?_, fun u v h ↦ ?_⟩
  · let e : (flagsOver W k).Hom (whole (kernelOver k hκ (-1) A).isSmooth) :=
      wholeHom W.isFlag_fromFlags.isSmooth (fun _ _ _ _ h ↦ h) (@hg A) (hA A)
    let e' := fromWhole (Q := kernelOver k hκ (-1) A) fun _ _ _ _ ↦
      subsingleton_of_mem_closed hκ fun _ ↦ rfl
    obtain ⟨ψ, -, h₃⟩ := h₂ (isWhole_whole (kernelOver k hκ (-1) A).isSmooth)
      (@hp (kernelColumns κ A)) rfl HEq.rfl (e := e) (@hg A) HEq.rfl (hA A)
    have h₄ : e.pullMaps (e'.pullMaps u) = (flagsToLevel hκ fun _ ↦ rfl).pullMaps u :=
      e.pullMaps_pullMaps _ rfl u
    rw [levelClasses, AddMonoidHom.comp_apply, ← h₄, h₃, ← hA']
    exact AddMonoidHom.mem_range.2 ⟨_, rfl⟩
  · obtain ⟨ψ, h₃, h₄⟩ := h₂ (isWhole_kernelOver_zero hκ) (@hp (kernelColumns κ 0)) rfl HEq.rfl
      (e := flagsToLevel hκ fun _ ↦ rfl) (@hg 0) HEq.rfl (hA 0)
    rw [levelClasses, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, h₄, h₄, ← hA'] at h
    exact h₃ (injective_pullWeb_flagsToKernel c X @hq @hp @hg 0 h)

variable [DecidableEq ι] [Finite ι] [Finite W.Vertex]
  (hs : ∀ t i j, W.edge (W.right (κ t).vertex) ((κ t).col i) =
    W.edge (W.right (κ t).vertex) ((κ t).col j)) (hN : ClosedBaseChange N k F ℓ)
  {U V : OpenPart (W.stack k)} {r : ι → ℕ}
  (hr : ∀ t (L : Type) [Field L] [Algebra k L] (x : (W.stack k).Points L), x ∈ V.1 L → x ∉ U.1 L →
    (matrixStack.points L (((κ t).map k).onPoints x)).rank = r t)
  (hX : stratumSheaves F ℤ_[ℓ] U V X)

include hr hX

/-- The maps from a sheaf on a stratum to the pieces for all levels of a letter are a system of
classes with support. -/
theorem exists_isLevelSystem {A : ι → ℕ} (hA : ∀ s, A s ≤ m s) (t : ι) :
    ∃ (R : Type) (M M₀ : Type w) (_ : CommRing R) (_ : AddCommGroup M) (_ : Module R M)
      (_ : AddCommGroup M₀) (x : ℕ → R) (G : M₀ →+ M) (Q : ℕ → AddSubgroup M)
      (φ : ∀ n, Maps F ℓ (((Plus.singleFunctor _ 0).obj X)⟦i⟧)
        (kernelOver k hκ (-1) (Function.update A t n)) →+ M),
      IsLevelSystem (m t) (r t) x G Q φ (levelStep c hκ hs hN (σ := -1) (t := t) rfl _ A) := by
  have hq : (W.fromFlags.map k).IsSmooth := W.isFlag_fromFlags.isSmooth
  have hp (D) : ((W.fromRefined D).map k).IsSmooth := W.isSmooth_fromRefined D k
  have hg (A) : ((flagsToKernel κ A).map k).IsSmooth := isSmooth_flagsToKernel κ A k
  obtain ⟨φ, h₁, h₂, h₃⟩ := exists_flagClasses (X := X) (i := i) hκ c @hq @hp @hg
  let := c.module W.isFlag_fromFlags.coordinate ((inverseImage hq ℤ_[ℓ]).obj X)
  have h₄ (t) (n : Fin (m t)) (e : ℕ) (u) :
      φ (mulMaps c (P := flagsOver W k) (columnCharacter κ n k) e u) =
        columnVariable (ℓ := ℓ) κ t n ^ e • φ u :=
    (h₁ _ e u).trans (columnVariable_pow_smul c (φ u) n e).symm
  have h₅ (t) (A : ι → ℕ) := isSchurSystem_columnVariable c hκ (hs t) X @hq @hp @hg A
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, isLevelSystem_levelClasses hκ c hs hN hr hX h₄ (h₅ t A)
    (fun n _ ↦ h₂ _) (injective_levelClasses hκ c hs hN hr hX h₄
      (fun t A _ ↦ ⟨_, _, _, _, h₅ t A, fun n _ ↦ h₂ _⟩) h₃
        fun s ↦ (update_le_self_iff.2 (Nat.zero_le _) s).trans (hA s))⟩

end FurtherNotions.WebsterWilliamson
