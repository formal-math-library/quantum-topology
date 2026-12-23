import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Flags.Letters
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ChernMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Schur.Box

/-!
# The classes of a sheaf on the webs over a web

A sheaf on the quotient stack of a web has inverse images on those of all finer webs. Their classes
have inverse images for all maps between these webs. On the web in which all strands have the colour
one, they are combinations of Schur functions of Chern classes and of their powers.

## Main definitions

* `WebsterWilliamson.QuotientStack.Classes.pullOver`: the inverse image of classes.
* `WebsterWilliamson.QuotientStack.ChernClasses.module`: the action of polynomials in Chern classes.

## Main results

* `WebsterWilliamson.Web.Hom.IsFlag.injective_pull`: the web in which all strands have the colour
  one determines the classes.
* `WebsterWilliamson.Web.Hom.IsSplit.eq_zero_of_sum_pow`: powers of a Chern class are independent.
* `WebsterWilliamson.Web.Hom.Cuts.exists_bijective`: Schur functions are a basis.
-/

universe w

open CategoryTheory Abelian StatementNotions.EtaleCohomology JacobiTrudi
open MvPolynomial (X)
open FurtherNotions.WebsterWilliamson (compositeIso)

noncomputable section

namespace WebsterWilliamson

open QuotientStack Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]

namespace QuotientStack.Classes

variable {R S T U : QuotientStack k} {φ : Map S T} (hφ : φ.IsSmooth) {θ : Map T U}
  (hθ : θ.IsSmooth) {ψ : Map S U} (hψ : ψ.IsSmooth) (h : θ.comp φ = ψ)
  (Y : Sheaf (etaleTopology U F) (ModuleCat.{0} ℤ_[ℓ]))

/-- The inverse image of classes, for the inverse images of a sheaf. -/
def pullOver : Classes ((inverseImage hθ ℤ_[ℓ]).obj Y) →ₗ[ℤ_[ℓ]]
    Classes ((inverseImage hψ ℤ_[ℓ]).obj Y) :=
  comap ((compositeIso F ℓ @hθ @hφ @hψ h).inv.app Y) ∘ₗ pull @hφ _

variable {Y}

theorem pullOver_product {d : ℕ} (z : TwistClasses F ℓ T d)
    (x : Classes ((inverseImage hθ ℤ_[ℓ]).obj Y)) : pullOver @hφ @hθ @hψ h Y (product z x) =
      product (z.pull @hφ) (pullOver @hφ @hθ @hψ h Y x) := by
  rw [pullOver, LinearMap.comp_apply, pull_product, comap_product]
  rfl

theorem pullOver_mul_pow (c : ChernClasses.{w} k F ℓ) {χ : Character S} {χ' : Character T}
    (h' : χ'.pullback φ = χ) (i : ℕ) (x : Classes ((inverseImage hθ ℤ_[ℓ]).obj Y)) :
    pullOver @hφ @hθ @hψ h Y ((c.mul χ' ^ i) x) =
      (c.mul χ ^ i) (pullOver @hφ @hθ @hψ h Y x) := by
  rw [pullOver, LinearMap.comp_apply, c.pull_mul_pow @hφ (χ := χ) fun A _ _ g ↦ by rw [← h']; rfl,
    c.comap_mul_pow]
  rfl

theorem injective_pullOver
    (hi : Function.Injective (pull @hφ ((inverseImage (F := F) hθ ℤ_[ℓ]).obj Y))) :
    Function.Injective (pullOver @hφ @hθ @hψ h Y) :=
  (bijective_comap ((compositeIso F ℓ @hθ @hφ @hψ h).inv.app Y)).1.comp hi

variable {χ : Map R S} (hχ : χ.IsSmooth) {ρ : Map R T} (hρ : ρ.IsSmooth) {π : Map R U}
  (hπ : π.IsSmooth) (h₁ : φ.comp χ = ρ) (h₂ : ψ.comp χ = π) (h₃ : θ.comp ρ = π)

include h₁ in
theorem pullOver_pullOver (x : Classes ((inverseImage hθ ℤ_[ℓ]).obj Y)) :
    pullOver @hχ @hψ @hπ h₂ Y (pullOver @hφ @hθ @hψ h Y x) = pullOver @hρ @hθ @hπ h₃ Y x := by
  subst h h₁ h₂
  refine (congrArg (comap _) ((pull_comap @hχ _ (pull @hφ _ x)).trans
    (congrArg (comap _) (pull_pull @hχ @hφ @hρ rfl _ x)))).trans ?_
  rw [comap_comap, comap_comap]
  refine congrArg (fun f ↦ comap f (pull @hρ _ x)) ?_
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ ?_))
  exact (congrArg₂ (· ≫ ·) (rfl : _ = 𝟙 _) (congrArg₂ (· ≫ ·) (rfl : _ = 𝟙 _) (rfl : _ = 𝟙 _)))

end QuotientStack.Classes

/-- The polynomials in the Chern classes of characters act on the classes of a sheaf. -/
abbrev QuotientStack.ChernClasses.module [IsAlgClosed F] (c : ChernClasses.{w} k F ℓ)
    {S : QuotientStack k} {σ : Type} (χ : σ → Character S)
    (P : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) :
    Module (MvPolynomial σ ℤ_[ℓ]) (Classes P) :=
  Module.compHom (Classes P) (c.eval χ (P := P)).toRingHom

namespace Web

variable {N : ℕ} [IsAlgClosed F] (c : ChernClasses.{w} k F ℓ)

include c in
/-- Flags in all strands of a web determine the classes. -/
theorem Hom.IsFlag.injective_pull {V W : Web N} [Finite W.Edge] {f : V.Hom W} (h : f.IsFlag)
    (hf : (f.map k).IsSmooth) (P : Sheaf (etaleTopology (W.stack k) F) (ModuleCat.{0} ℤ_[ℓ])) :
    Function.Injective (Classes.pull @hf P) := by
  induction hn : {a : W.Edge × Fin N | ∃ q ≠ a.2, W.edge a.1 q = W.edge a.1 a.2}.ncard using
    Nat.strong_induction_on generalizing W with
  | _ n ih =>
    by_cases hW : ∃ a : W.Edge × Fin N, ∃ q ≠ a.2, W.edge a.1 q = W.edge a.1 a.2
    · obtain ⟨⟨x, p⟩, ha⟩ := hW
      have : Finite (W.splitOff x p).Edge := ‹Finite W.Edge›
      have hs := W.isSplit_fromSplitOff x p
      have hs' : ((W.fromSplitOff x p).map k).IsSmooth := hs.isSmooth
      have hg : ((Hom.toSplitOff x p h).map k).IsSmooth := (h.splitOff x p).isSmooth
      refine Classes.injective_pull_comp @hg @hs' @hf rfl
        (ih _ (hn ▸ Set.ncard_lt_ncard ⟨?_, fun h' ↦ ?_⟩) (h.splitOff x p) @hg _ rfl)
        (hs.injective_pull c @hs' P)
      · exact fun b ⟨q, hq, hqb⟩ ↦ ⟨q, hq, W.edge_eq_of_splitEdge x p hqb⟩
      · obtain ⟨q, hq, hqp⟩ := h' ha
        exact hq (((W.splitEdge_self_eq_iff x p).1 hqp).resolve_right fun h ↦ h.2.1 rfl)
    · have hE := (f.isEquivalence_map_of_bijective k h.bijective_vertex h.bijective_edge h.vertex_eq
        fun x i j hij ↦ by
          by_contra hij'
          exact hW ⟨(x, j), i, fun h ↦ hij' (congrArg _ h), hij⟩).isAffineBundle
      exact (Classes.bijective_pull hE P).1

section Maps

variable {V M T W : Web N} {q : V.Hom W} (hq : (q.map k).IsSmooth) {p : T.Hom W}
  (hp : (p.map k).IsSmooth) {g : V.Hom T} (hg : (g.map k).IsSmooth) (h : p.comp g = q) {x : T.Edge}
  {Y : Sheaf (etaleTopology (W.stack k) F) (ModuleCat.{0} ℤ_[ℓ])}

variable (Y) in
/-- The inverse images of classes for a map of webs over a third one. -/
def pullWeb : Classes ((inverseImage hp ℤ_[ℓ]).obj Y) →ₗ[ℤ_[ℓ]]
    Classes ((inverseImage hq ℤ_[ℓ]).obj Y) :=
  Classes.pullOver @hg @hp @hq ((Hom.map_comp p g).trans (congrArg (Hom.map k) h)) Y

omit [IsAlgClosed F] in
theorem injective_pullWeb
    (hi : ∀ P : Sheaf (etaleTopology (T.stack k) F) (ModuleCat.{0} ℤ_[ℓ]),
      Function.Injective (Classes.pull @hg P)) : Function.Injective (pullWeb @hq @hp @hg h Y) :=
  Classes.injective_pullOver @hg @hp @hq _ (hi _)

/-- Schur functions of the Chern classes of some strands are products with Schur classes. -/
theorem pullWeb_product_schurClass {n l : ℕ} {e : Fin n ↪ Fin N}
    (he : T.IsUnion x e) (b : Fin l → ℕ)
    (hs : ∀ j i, V.edge (g.edge x) i = V.edge (g.edge x) (e j) → i = e j)
    (y : Classes ((inverseImage hp ℤ_[ℓ]).obj Y)) :
    pullWeb @hq @hp @hg h Y (Classes.product (T.schurClass c he b) y) =
      c.eval (fun j ↦ V.strandCharacter k (g.edge x) (e j) (hs j)) (jtDet (completeHom X) b)
        (pullWeb @hq @hp @hg h Y y) := by
  rw [pullWeb, Classes.pullOver_product, pull_schurClass c he b @hg (isUnion_of_split hs),
    schurClass_eq_value, c.eval_eq_product _ (Schur.isHomogeneous_jtDet _ b)]

omit [IsAlgClosed F] in
/-- The inverse images of classes for a composite of two maps. -/
theorem pullWeb_pullWeb {f : M.Hom T} (hf : (f.map k).IsSmooth) {p' : M.Hom W}
    (hp' : (p'.map k).IsSmooth) (hpf : p.comp f = p') {g' : V.Hom M} (hg' : (g'.map k).IsSmooth)
    (hfg : f.comp g' = g) (h' : p'.comp g' = q) (y : Classes ((inverseImage hp ℤ_[ℓ]).obj Y)) :
    pullWeb @hq @hp' @hg' h' Y (pullWeb @hp' @hp @hf hpf Y y) = pullWeb @hq @hp @hg h Y y :=
  Classes.pullOver_pullOver @hf @hp @hp' _ @hg' @hg @hq
    ((Hom.map_comp f g').trans (congrArg (Hom.map k) hfg)) _ _ y

/-- If an index is split off, then the powers of its Chern class are independent. -/
theorem Hom.IsSplit.eq_zero_of_sum_pow {f : M.Hom T} {i : Fin N} (hf : f.IsSplit x i) {r : ℕ}
    (hr : Fintype.card {a // T.edge x a = T.edge x i} = r) {g' : V.Hom M}
    (hg' : (g'.map k).IsSmooth) (hfg : f.comp g' = g)
    (hi : ∀ P : Sheaf (etaleTopology (M.stack k) F) (ModuleCat.{0} ℤ_[ℓ]),
      Function.Injective (Classes.pull @hg' P)) {χ : Character (V.stack k)}
    (hχ : hf.character.pullback (g'.map k) = χ)
    {y : Fin r → Classes ((inverseImage hp ℤ_[ℓ]).obj Y)}
    (hy : ∑ e : Fin r, (c.mul χ ^ (e : ℕ)) (pullWeb @hq @hp @hg h Y (y e)) = 0) : y = 0 := by
  subst hfg h
  have hfs : (f.map k).IsSmooth := hf.isSmooth
  have hpf : ((p.comp f).map k).IsSmooth := Hom.isSmooth_comp @hp @hfs
  have h₁ (e : Fin r) := pullWeb_pullWeb @hq @hp @hg rfl @hfs @hpf rfl @hg' rfl rfl (y e)
  have h₂ (e : ℕ) (z : Classes ((inverseImage hpf ℤ_[ℓ]).obj Y)) :
      pullWeb @hq @hpf @hg' rfl Y ((c.mul hf.character ^ e) z) =
        (c.mul χ ^ e) (pullWeb @hq @hpf @hg' rfl Y z) :=
    Classes.pullOver_mul_pow @hg' @hpf @hq _ c hχ e z
  have h₃ (e : ℕ) (z : Classes ((inverseImage hp ℤ_[ℓ]).obj Y)) :
      (c.mul hf.character ^ e) (pullWeb @hpf @hp @hfs rfl Y z) = Classes.comap
        ((compositeIso F ℓ @hp @hfs @hpf rfl).inv.app Y)
          ((c.mul hf.character ^ e) (Classes.pull @hfs _ z)) :=
    (c.comap_mul_pow _ _ _ _).symm
  simp only [← h₁, ← h₂, h₃, ← map_sum] at hy
  refine (hf.bijective_sum_pow c @hfs hr _).1 ?_
  refine .trans (b := 0) ?_ (by simp)
  refine (Classes.bijective_comap ((compositeIso F ℓ @hp @hfs @hpf rfl).inv.app Y)).1 ?_
  exact (Classes.injective_pullOver @hg' @hpf @hq _ (hi _) (hy.trans (map_zero _).symm)).trans
    (map_zero _).symm

/-- The Schur basis, where all strands have the colour one. -/
theorem Hom.Cuts.exists_bijective {f : M.Hom T} {D : T.Edge → Set (Fin N)} (hf : f.Cuts D) {n r : ℕ}
    {e : Fin n ↪ Fin N} (hx : D x = Set.range e) (hD : ∀ y ≠ x, D y = ∅)
    (hs : ∀ i j, T.edge x (e i) = T.edge x (e j)) (hn : n ≤ r)
    (hr : ∀ i, Fintype.card {q // T.edge x q = T.edge x (e i)} = r) {p' : M.Hom W}
    (hp' : (p'.map k).IsSmooth) (hpf : p.comp f = p') {g' : V.Hom M} (hg' : (g'.map k).IsSmooth)
    (hfg : f.comp g' = g) (h' : p'.comp g' = q)
    (hV : ∀ j i, V.edge (g'.edge (f.edge x)) i = V.edge (g'.edge (f.edge x)) (e j) → i = e j) :
    ∃ B : (Schur.Box n r → Classes ((inverseImage hp ℤ_[ℓ]).obj Y)) →
        Classes ((inverseImage hp' ℤ_[ℓ]).obj Y),
      Function.Bijective B ∧ ∀ y, pullWeb @hq @hp' @hg' h' Y (B y) =
        ∑ b, c.eval (fun j ↦ V.strandCharacter k (g'.edge (f.edge x)) (e j) (hV j))
          (jtDet (completeHom X) fun j ↦ b.1 j) (pullWeb @hq @hp @hg h Y (y b)) := by
  have hfs : (f.map k).IsSmooth := hf.isSmooth k
  have hB := hf.bijective_sum_schurClass c hx hD @hfs hs hn hr ((inverseImage hp ℤ_[ℓ]).obj Y)
  refine ⟨fun y ↦ ∑ b : Schur.Box n r, Classes.product (M.schurClass c (hf.isUnion hx)
    (Fin.val ∘ b.1)) (pullWeb @hp' @hp @hfs hpf Y (y b)), ?_, fun y ↦ ?_⟩
  · refine (congrArg Function.Bijective (funext fun y ↦ ?_)).mpr ((Classes.bijective_comap
      ((compositeIso F ℓ @hp @hfs @hp' ((Hom.map_comp p f).trans
        (congrArg (Hom.map k) hpf))).inv.app Y)).comp hB)
    rw [Function.comp_apply, map_sum]
    exact Finset.sum_congr rfl fun b _ ↦ (Classes.comap_product _ _ _).symm
  · rw [map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [pullWeb_product_schurClass c @hq @hp' @hg' h' _ _ hV]
    exact congrArg _ (pullWeb_pullWeb @hq @hp @hg h @hfs @hp' hpf @hg' hfg h' (y b))

end Maps

end Web

end WebsterWilliamson
