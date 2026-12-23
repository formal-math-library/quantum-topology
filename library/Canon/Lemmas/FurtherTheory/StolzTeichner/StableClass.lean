import Canon.Lemmas.FurtherTheory.StolzTeichner.Conjugation
import Canon.Lemmas.FurtherTheory.StolzTeichner.LoopClass

/-!
# Homomorphisms from the homotopy groups of an orthogonal spectrum

An element of the colimit `π_kX = colim π_{k+e}(X_e)` is the class of a loop `Iᵈ → X_e` with
`d = k + e`. A map on loops that respects homotopies, concatenations and stabilisations is a
homomorphism from `π_kX`.

## Main definitions

* `FurtherTheory.classLift`: the homomorphism with given values on the classes of loops.
-/

open CategoryTheory Limits

noncomputable section

namespace FurtherTheory

open StableConjugation

variable {X : OrthogonalSpectrum.{0}} {k : ℤ} {d e : ℕ}

/-- The class of a concatenation of loops, in any coordinate, is the sum of the classes. -/
theorem naiveClass_transAt (hd : (d : ℤ) = k + e) (he : (-k).toNat + 2 ≤ e) (i : Fin d)
    (p q : GenLoop (Fin d) (X.X e) (X.base e)) :
    X.naiveClass k hd he ⟦GenLoop.transAt i p q⟧ =
      X.naiveClass k hd he ⟦p⟧ + X.naiveClass k hd he ⟦q⟧ := by
  obtain ⟨j, rfl⟩ : ∃ j, e = (-k).toNat + j + 2 := ⟨e - ((-k).toNat + 2), by omega⟩
  obtain rfl : d = k.toNat + j + 2 := by omega
  let a : (X.naiveLevels k).obj j := Additive.ofMul ⟦p⟧
  let b : (X.naiveLevels k).obj j := Additive.ofMul ⟦q⟧
  refine (naiveClass_eq X k j _ _ _).trans (Eq.trans ?_
    (congrArg₂ (· + ·) (naiveClass_eq X k j _ _ ⟦p⟧) (naiveClass_eq X k j _ _ ⟦q⟧)).symm)
  refine (congrArg (colimit.ι (X.naiveLevels k) j) (a₂ := b + a) ?_).trans
    ((map_add (colimit.ι (X.naiveLevels k) j).hom b a).trans (add_comm _ _))
  exact congrArg Additive.ofMul (HomotopyGroup.mul_spec (i := i) (p := q) (q := p)).symm

/-- Every element of `π_kX` is the class of a loop. -/
theorem exists_naiveClass (x : X.naiveHomotopyGroup k) :
    ∃ (d e : ℕ) (hd : (d : ℤ) = k + e) (he : (-k).toNat + 2 ≤ e)
      (p : GenLoop (Fin d) (X.X e) (X.base e)), X.naiveClass k hd he ⟦p⟧ = x := by
  obtain ⟨j, y, rfl⟩ := Concrete.colimit_exists_rep (X.naiveLevels k) x
  obtain ⟨p, hp⟩ := Quotient.exists_rep (Additive.toMul y)
  refine ⟨k.toNat + j + 2, (-k).toNat + j + 2, by omega, by omega, p, ?_⟩
  exact (naiveClass_eq X k j _ _ ⟦p⟧).trans
    (congrArg (fun z => colimit.ι (X.naiveLevels k) j (Additive.ofMul z)) hp)

theorem mapLoop_stabilize {Y : OrthogonalSpectrum.{0}} (φ : MatrixGroupSpectrum.Hom X Y)
    (p : GenLoop (Fin d) (X.X e) (X.base e)) :
    mapLoop φ (stabilize X p) = stabilize Y (mapLoop φ p) :=
  GenLoop.ext _ _ fun _ => φ.f_σ e 1 (e + 1) rfl _ _

variable (X k) in
/-- The homomorphism from `π_kX` to an abelian group with given values on the classes of loops
`Iᵈ → X_e`, where `d = k + e`. -/
def classLift {G : Type} [AddCommGroup G] (f : ∀ d e : ℕ, (d : ℤ) = k + e → (-k).toNat + 2 ≤ e →
      GenLoop (Fin d) (X.X e) (X.base e) → G)
    (hf : ∀ d e hd he p q, GenLoop.Homotopic p q → f d e hd he p = f d e hd he q)
    (hf' : ∀ d e hd he i p q, f d e hd he (GenLoop.transAt i p q) = f d e hd he p + f d e hd he q)
    (hf'' : ∀ d e hd he p,
      f (d + 1) (e + 1) (by omega) (by omega) (stabilize X p) = f d e hd he p) :
    X.naiveHomotopyGroup k →+ G :=
  (colimit.desc (X.naiveLevels k) {
    pt := AddCommGrpCat.of G
    ι := NatTrans.ofSequence (fun j => AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun x =>
        Quotient.lift (f (k.toNat + j + 2) ((-k).toNat + j + 2) (by omega) (by omega))
          (hf _ _ _ _) (Additive.toMul x)) (by
          rintro ⟨p⟩ ⟨q⟩
          exact (congrArg (Quotient.lift _ (hf _ _ _ _)) (HomotopyGroup.mul_spec (i := 0))).trans
            ((hf' _ _ _ _ 0 q p).trans (add_comm _ _)))))
      fun j => by
        ext x
        obtain ⟨p, hp⟩ := Quotient.exists_rep (Additive.toMul x)
        obtain rfl : x = Additive.ofMul ⟦p⟧ := congrArg Additive.ofMul hp.symm
        refine (congrArg _ (naiveLevels_map_succ X k j _)).trans ?_
        exact hf'' (k.toNat + j + 2) ((-k).toNat + j + 2) (by omega) (by omega) p }).hom

theorem classLift_naiveClass {G : Type} [AddCommGroup G] (f hf hf' hf'') (hd : (d : ℤ) = k + e)
    (he : (-k).toNat + 2 ≤ e) (p : GenLoop (Fin d) (X.X e) (X.base e)) :
    classLift X k (G := G) f hf hf' hf'' (X.naiveClass k hd he ⟦p⟧) = f d e hd he p := by
  obtain ⟨j, rfl⟩ : ∃ j, e = (-k).toNat + j + 2 := ⟨e - ((-k).toNat + 2), by omega⟩
  obtain rfl : d = k.toNat + j + 2 := by omega
  refine (congrArg (classLift X k f hf hf' hf'') (naiveClass_eq X k j hd he ⟦p⟧)).trans ?_
  exact colimit.ι_desc_apply _ _ _

end FurtherTheory
