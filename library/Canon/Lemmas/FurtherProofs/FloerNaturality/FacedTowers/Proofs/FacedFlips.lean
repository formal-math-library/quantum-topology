/-
The flip of a pair of handlebodies, read on the two faces of a double.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.FacedTowers.Proofs.ExchangedFaces
import Canon.Lemmas.FurtherProofs.FloerNaturality.FacedTowers.Proofs.FacedPairs
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.SurgeryComposites

/-!
# Flips of pairs

The object of a pair of handlebodies and that of the pair on the other side of the surface are
joined by the bends of towers on the two faces of the double. This flip commutes with surgeries, up
to the endomorphism that compares births.

## Main definitions

* `FurtherProofs.FloerNaturality.IsFlip`: the flip of a pair.

## Main results

* `FurtherProofs.FloerNaturality.SurgeryTheory.exists_towerBend_lowerHom`: the bends of a tower
  commute with surgeries on the first handlebody;
* `FurtherProofs.FloerNaturality.HasFaces.exists_isFlip`: flips exist;
* `FurtherProofs.FloerNaturality.HasFaces.isFlip_comp`: flips commute with surgeries.
-/

noncomputable section

open CategoryTheory Set Canon FloerAnalysis
open scoped Manifold ContDiff

universe v w

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F F' D : BasedSurface} {C : Type v} [Category.{w} C]

namespace SurgeryTheory

variable (T : SurgeryTheory C)

/-- **Surgeries on the first handlebody commute with the bends of a tower.** -/
theorem exists_towerBend_lowerHom (t : Tower F D) {P Q : T.Pair F} (h : T.LowerSurgery P Q) :
    ∃ l : T.LowerSurgery (T.towerPair t P) (T.towerPair t Q),
      (T.towerBend t P).hom ≫ T.lowerHom l = T.lowerHom h ≫ (T.towerBend t Q).hom := by
  have key : ∀ {A B A' B' A'' B'' : C} {a : A ⟶ A'} {b : A' ⟶ A''} {a' : B ⟶ B'} {b' : B' ⟶ B''}
      {h : A ⟶ B} {h' : A' ⟶ B'} {h'' : A'' ⟶ B''}, a ≫ h' = h ≫ a' → b ≫ h'' = h' ≫ b' →
        (a ≫ b) ≫ h'' = h ≫ a' ≫ b' := fun h₁ h₂ => by
    rw [Category.assoc, h₂, reassoc_of% h₁]
  induction t with
  | refl => exact ⟨h, (Category.id_comp _).trans (Category.comp_id _).symm⟩
  | move g t ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨T.lowerSurgery_move g l, key hl (T.lowerHom_map g l _ rfl rfl).symm⟩
  | handle K e t ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨T.lowerSurgery_bend K e l, key hl (T.bendIso_lowerHom K e l)⟩

variable {T}

/-- The maps of surgeries on the first handlebody are carried along equalities of pairs. -/
theorem exists_lowerHom_eq {P P' Q Q' : T.Pair F} (hP : P = P') (hQ : Q = Q')
    (h : T.LowerSurgery P' Q') : ∃ h' : T.LowerSurgery P Q,
      T.lowerHom h' ≫ eqToHom (congrArg T.obj hQ) = eqToHom (congrArg T.obj hP) ≫ T.lowerHom h := by
  subst hP hQ
  exact ⟨h, by simp⟩

/-- Two morphisms that are joined by towers which reach one pair on both sides. -/
theorem comp_eq_of_towers {P Q : T.Pair F} {P' Q' : T.Pair F'} {t s : Tower F D} {t' : Tower F' D}
    (hP : T.towerPair t P = T.towerPair t' P') (hQ : T.towerPair s Q = T.towerPair t' Q')
    {a : T.obj P ⟶ T.obj Q} (ha : ∀ l : T.LowerSurgery (T.towerPair t P) (T.towerPair s Q),
      (T.towerBend t P).hom ≫ T.lowerHom l = a ≫ (T.towerBend s Q).hom)
    (h : T.LowerSurgery P' Q') {φ : T.obj P' ⟶ T.obj P} {ψ : T.obj Q' ⟶ T.obj Q}
    (hφ : φ ≫ (T.towerBend t P).hom ≫ eqToHom (congrArg T.obj hP) = (T.towerBend t' P').hom)
    (hψ : ψ ≫ (T.towerBend s Q).hom ≫ eqToHom (congrArg T.obj hQ) = (T.towerBend t' Q').hom) :
    φ ≫ a = T.lowerHom h ≫ ψ := by
  obtain ⟨l', hl'⟩ := T.exists_towerBend_lowerHom t' h
  obtain ⟨l, hl⟩ := exists_lowerHom_eq hP hQ l'
  rw [← cancel_mono ((T.towerBend s Q).hom ≫ eqToHom (congrArg T.obj hQ)), Category.assoc,
    Category.assoc, hψ, ← hl', ← hφ, ← reassoc_of% ha l, hl]
  simp only [Category.assoc]

end SurgeryTheory

/-- A flip does not depend on the towers when their bends do not. -/
theorem BendTheory.flip_comp {T : BendTheory C} {P : T.Pair F} {P' : T.Pair F'} {t t₁ : Tower F D}
    {t' t₁' : Tower F' D} {A : C} (θ : A ≅ T.obj P') (h : T.towerPair t P = T.towerPair t' P')
    (h₁ : T.towerPair t₁ P = T.towerPair t₁' P') (e : T.towerPair t P = T.towerPair t₁ P)
    (e' : T.towerPair t' P' = T.towerPair t₁' P')
    (h₂ : (T.towerBend t P).hom ≫ eqToHom (congrArg T.obj e) = (T.towerBend t₁ P).hom)
    (h₂' : (T.towerBend t' P').hom ≫ eqToHom (congrArg T.obj e') = (T.towerBend t₁' P').hom) :
    (θ ≪≫ T.towerBend t' P' ≪≫ eqToIso (congrArg T.obj h.symm) ≪≫ (T.towerBend t P).symm).hom ≫
      (T.towerBend t₁ P).hom ≫ eqToHom (congrArg T.obj h₁) =
        θ.hom ≫ (T.towerBend t₁' P').hom := by
  rw [← h₂, ← h₂']
  simp

variable {σ : F' → F} {O : Set F} {u : F → D} {v : F' → D}
  {p q : FundamentalGroup D D.point →* FundamentalGroup F F.point}
  {p' q' : FundamentalGroup D D.point →* FundamentalGroup F' F'.point} {U : Body D}
  {M : ModelTheory bodyPairs C} {N : SurgeryModel bodySurgeries M}
  {τ : ∀ {F : BasedSurface} (P : N.toSurgeryTheory.Pair F),
    N.toSurgeryTheory.obj P ⟶ N.toSurgeryTheory.obj P}

/-- The handlebody has a complete system in the open part `O` of the surface. -/
def Body.IsIn (O : Set F) (X : Body F) : Prop :=
  ∃ (n : ℕ) (a : Fin n → SimpleClosedCurve (𝓡 2) F), X.IsCompleteSystem a ∧ ∀ i, (a i).range ⊆ O

variable (σ O u v p q p' q' U N) in
/-- The endomorphism `φ` of the object of a pair is the isomorphism `θ` to the object of the pair on
the other side of the surface, followed by the bends of towers on the two faces of the double. -/
def IsFlip {s : Diffeo F.reverse F'} {P : BodyPair F}
    (θ : N.toSurgeryTheory.obj P ≅ N.toSurgeryTheory.obj (P.turn.move s))
    (φ : N.toSurgeryTheory.obj P ⟶ N.toSurgeryTheory.obj P) : Prop :=
  ∀ {X : Body F} [X.Normal] {X' : Body F'} [X'.Normal] (_ : P.upper = X)
    (_ : (P.turn.move s).upper = X') {t : Tower F D} (_ : t.IsOnFace O u p q U X) {t' : Tower F' D}
    (_ : t'.IsOnFace (σ ⁻¹' O) v p' q' U X')
    (h : N.toSurgeryTheory.towerPair t P = N.toSurgeryTheory.towerPair t' (P.turn.move s)),
    φ ≫ (N.toSurgeryTheory.towerBend t P).hom ≫ eqToHom (congrArg N.toSurgeryTheory.obj h) =
      θ.hom ≫ (N.toSurgeryTheory.towerBend t' (P.turn.move s)).hom

/-- Towers on the second face for the first handlebody exist. -/
theorem HasFaces.exists_isOnFace (hF : HasFaces σ O u v p q p' q' U) {s : Diffeo F.reverse F'}
    (hs : ∀ x, σ (s x) = x) (hT : M.toBendTheory.Commutes) (hB : M.toBendTheory.BirthsAgree)
    (hU : ∃ (g : ℕ) (c : Fin g → SimpleClosedCurve (𝓡 2) D), U.IsCompleteSystem c)
    {P : BodyPair F} (hO : Body.IsIn O P.lower) {X' : Body F'} [X'.Normal]
    (hX' : (P.turn.move s).upper = X') :
    ∃ t : Tower F' D, t.IsOnFace (σ ⁻¹' O) v p' q' U X' := by
  subst hX'
  obtain ⟨n, a, ha, haO⟩ := hO
  refine hF.lower.exists_isOnFace (P := P.turn.move s) hT hB hU rfl
    (a := fun i => (a i).mapDiffeomorph s.toDiffeomorph)
    (ha.reverse.map s fun i => ((a i).range_mapDiffeomorph _).symm) fun i => ?_
  rintro _ ⟨x, rfl⟩
  show σ (s (a i x)) ∈ O
  rw [hs]
  exact haO i ⟨x, rfl⟩

/-- **The flip of a pair** exists. -/
theorem HasFaces.exists_isFlip (hF : HasFaces σ O u v p q p' q' U) {s : Diffeo F.reverse F'}
    (hs : ∀ x, σ (s x) = x) (hT : M.toBendTheory.TowersAgree) {P : BodyPair F} (hP : P.IsTorsion)
    (θ : N.toSurgeryTheory.obj P ≅ N.toSurgeryTheory.obj (P.turn.move s)) :
    ∃ φ, IsIso φ ∧ IsFlip σ O u v p q p' q' U N θ φ := by
  have := P.normal_upper
  have := (P.turn.move s).normal_upper
  by_cases h₀ : ∃ (t : Tower F D) (t' : Tower F' D), t.IsOnFace O u p q U P.upper ∧
    t'.IsOnFace (σ ⁻¹' O) v p' q' U (P.turn.move s).upper
  swap
  · refine ⟨𝟙 _, inferInstance, ?_⟩
    rintro X _ X' _ rfl rfl t ht t' ht' h
    exact absurd ⟨t, t', ht, ht'⟩ h₀
  obtain ⟨t, t', ht, ht'⟩ := h₀
  have h := hF.towerPair_eq M hs hP rfl rfl ht ht'
  refine ⟨(θ ≪≫ N.toSurgeryTheory.towerBend t' (P.turn.move s) ≪≫
    eqToIso (congrArg N.toSurgeryTheory.obj h.symm) ≪≫ (N.toSurgeryTheory.towerBend t P).symm).hom,
    inferInstance, ?_⟩
  rintro X _ X' _ rfl rfl t₁ ht₁ t₁' ht₁' h₁
  have e := h.trans (hF.towerPair_eq M hs hP rfl rfl ht₁ ht').symm
  have e' := h.symm.trans (hF.towerPair_eq M hs hP rfl rfl ht ht₁')
  exact BendTheory.flip_comp θ h h₁ e e' (ht.towerBend_eq hF.upper hT ht₁ rfl e)
    (ht'.towerBend_eq hF.lower hT ht₁' rfl e')

/-- **Flips commute with surgeries** up to the endomorphisms that compare births. -/
theorem HasFaces.isFlip_comp (hF : HasFaces σ O u v p q p' q' U) {s : Diffeo F.reverse F'}
    (hs : ∀ x, σ (s x) = x) (hτ : N.toSurgeryTheory.ComparesBirths τ)
    (hT : M.toBendTheory.Commutes) (hB : M.toBendTheory.BirthsAgree)
    (hU : ∃ (g : ℕ) (c : Fin g → SimpleClosedCurve (𝓡 2) D), U.IsCompleteSystem c)
    {P Q : BodyPair F} (h : P.IsUpperSurgery Q) (hO : Body.IsIn O P.lower)
    (hO' : IsExchangeIn O P.upper Q.upper)
    {θ : N.toSurgeryTheory.obj P ≅ N.toSurgeryTheory.obj (P.turn.move s)}
    {θ' : N.toSurgeryTheory.obj Q ≅ N.toSurgeryTheory.obj (Q.turn.move s)}
    (hθ : N.toSurgeryTheory.upperHom h ≫ θ'.hom =
      θ.hom ≫ N.toSurgeryTheory.lowerHom (h.turn.move s))
    {φ : N.toSurgeryTheory.obj P ⟶ N.toSurgeryTheory.obj P}
    {φ' : N.toSurgeryTheory.obj Q ⟶ N.toSurgeryTheory.obj Q}
    (hφ : IsFlip σ O u v p q p' q' U N θ φ) (hφ' : IsFlip σ O u v p q p' q' U N θ' φ') :
    φ ≫ N.toSurgeryTheory.upperHom h ≫ τ Q = N.toSurgeryTheory.upperHom h ≫ φ' := by
  have := P.normal_upper
  have := Q.normal_upper
  have := (P.turn.move s).normal_upper
  obtain ⟨t, r, ht, hr, hl⟩ := hF.upper.exists_towers hτ hT hB hU h rfl rfl hO'
  obtain ⟨t', ht'⟩ := hF.exists_isOnFace hs hT hB hU hO rfl
  have e := hF.towerPair_eq M hs h.left rfl rfl ht ht'
  have hX' : (Q.turn.move s).upper = (P.turn.move s).upper :=
    congrArg (Subgroup.map s.loops) h.lower_eq
  have e' := hF.towerPair_eq M hs h.right rfl hX' hr ht'
  have h₁ := hφ rfl rfl ht ht' e
  have h₂ := hφ' rfl hX' hr ht' e'
  have h₃ := N.toSurgeryTheory.comp_eq_of_towers e e' (a := N.toSurgeryTheory.upperHom h ≫ τ Q)
    (fun l => (hl l).trans (Category.assoc _ _ _).symm) (h.turn.move s) (φ := θ.inv ≫ φ)
    (ψ := θ'.inv ≫ φ') (by rw [Category.assoc, h₁, Iso.inv_hom_id_assoc])
    (by rw [Category.assoc, h₂, Iso.inv_hom_id_assoc])
  rw [Category.assoc, Iso.inv_comp_eq, ← reassoc_of% hθ, Iso.hom_inv_id_assoc] at h₃
  exact h₃

end FurtherProofs.FloerNaturality

end
