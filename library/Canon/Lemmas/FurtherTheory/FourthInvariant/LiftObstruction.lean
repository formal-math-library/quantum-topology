/-
Lifts of monoidal functors to the Picard 2-group.
-/
import Canon.Lemmas.FurtherTheory.FourthInvariant.LiftClass
import Canon.Lemmas.FurtherTheory.FourthInvariant.SectorFrame
import Canon.TensorCat.Picard.FourthKInvariant

/-!
# The k-invariant `k₄` obstructs lifts to `BPic(C)`

* `FurtherTheory.FourthInvariant.exists_lift_iff`: let a cochain of `BPic(C)` grow with the
  associativity isomorphisms and have a coboundary that comes from `BAut^br(C)`.  A monoidal functor
  to `Aut^br(C)` lifts to `BPic(C)` exactly when the class of that coboundary pulls back to zero.
* `FurtherTheory.FourthInvariant.IsFourthKInvariant.exists_lift_iff`: it lifts exactly when the
  k-invariant pulls back to zero.
-/

noncomputable section

namespace FurtherTheory.FourthInvariant

open TensorCat CategoryTheory MonoidalCategory

universe w s v₁ u₁

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier] {K : Type u₁} [Category.{v₁} K]
  [MonoidalCategory K] [IsCategoricalGroup K]

/-- **A class of `BAut^br(C)` that obstructs lifts.**  It is that of a cocycle which becomes a
coboundary over `BPic(C)`, of a cochain that grows with the associativity isomorphisms. -/
theorem exists_lift_iff {A : Type s} [AddCommGroup A] (φ : Additive kˣ ≃+ A)
    {hC : HasTrivialMugerCenter C.carrier}
    {c : (coboundary (BraidedAutGroupoid k C.carrier) A 4).ker}
    {u : (sectorClass hC).Simplex (Fin 4) → A}
    (hd : ∀ x : (sectorClass hC).Simplex (Fin 5),
      ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • u (x.face i) = c.1 (projection x))
    (hu : ∀ x z, u (x.scale z) = u x + φ (Additive.ofMul z))
    (F : MonoidalFunctor K (BraidedAutGroupoid k C.carrier)) :
    (∃ l : ∀ {n : ℕ}, Simplex K (Fin (n + 1)) → (sectorClass hC).Simplex (Fin (n + 1)),
      (∀ {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) (x : Simplex K (Fin (n + 1))),
        l (x.pullback f) = (l x).pullback _ f) ∧
      ∀ {n : ℕ} (x : Simplex K (Fin (n + 1))), projection (l x) = x.map F) ↔
    classifyingCohomology.map F A 4 (classifyingCohomology.mk c) = 0 := by
  have : Simple (𝟙_ C.carrier) := IsFusion.simple_unit k C.carrier
  obtain ⟨S, ⟨t⟩⟩ := AutSectors.exists_identifications hC
  obtain ⟨a⟩ := t.nonempty_associators
  exact BimodClass.exists_lift_iff_map_eq_zero (S := sectorClass hC)
    (fun b => ⟨⟨fun i j h => S.sector (b.edge i j h), fun h h' => t.1 (b.triangle h h')⟩,
      fun h h' h'' => a _ _ _ _ (b.triangle_assoc h h' h'')⟩)
    (fun _ _ => rfl) (fun _ _ _ _ _ _ => (t.2 _).1) projection
    (AutSectors.projection_eq t) φ
    (fun x y z h => (congrArg u (BimodClass.Simplex.toPre_injective h)).trans (hu x z)) hd F

/-- **A monoidal functor to `Aut^br(C)` lifts to `BPic(C)`** exactly when the k-invariant pulls back
to zero. -/
theorem IsFourthKInvariant.exists_lift_iff
    {κ : classifyingCohomology (BraidedAutGroupoid k C.carrier) (Additive kˣ) 4}
    (h : IsFourthKInvariant C κ) (hC : HasTrivialMugerCenter C.carrier)
    (F : MonoidalFunctor K (BraidedAutGroupoid k C.carrier)) :
    (∃ l : ∀ {n : ℕ}, Simplex K (Fin (n + 1)) → (sectorClass hC).Simplex (Fin (n + 1)),
      (∀ {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) (x : Simplex K (Fin (n + 1))),
        l (x.pullback f) = (l x).pullback _ f) ∧
      ∀ {n : ℕ} (x : Simplex K (Fin (n + 1))), projection (l x) = x.map F) ↔
    classifyingCohomology.map F (Additive kˣ) 4 κ = 0 := by
  obtain ⟨_, c, u, rfl, hd, hu⟩ := h
  exact FourthInvariant.exists_lift_iff (AddEquiv.refl _) hd hu F

end FurtherTheory.FourthInvariant

end
