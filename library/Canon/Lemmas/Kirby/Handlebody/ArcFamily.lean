import Canon.Lemmas.Kirby.Handlebody.RingNatural

/-!
# Families of parallels of a marked strand

A marked strand at the right edge gives, for every bundle, the diagram with the strand replaced
by the bundle. The families that arise so are closed under composition and include rings and
diagrams beside the strand.
-/

open CategoryTheory MonoidalCategory

namespace Kirby.KirbyTangleCat

open KirbyDiagram

/-- A family over bundles which, after any number of first parallels, consists of the parallels
of a marked strand. -/
def IsArcFamily {L M : KirbyTangleCat} (Φ : ∀ A : KirbyTangleCat, L ⊗ A ⟶ M ⊗ A) : Prop :=
  ∀ j : ℕ, ∃ T : MarkedStrand (L.ends + j) 0 (M.ends + j) 0,
    ∀ k : ℕ, HEq (homMk (T.realize k)) (Φ ⟨j + k⟩)

theorem exists_markedStrand_cast {l l' m m' : ℕ} (hl : l = l') (hm : m = m')
    (T : MarkedStrand l 0 m 0) :
    ∃ T' : MarkedStrand l' 0 m' 0, ∀ k, HEq (homMk (T'.realize k)) (homMk (T.realize k)) := by
  subst hl hm
  exact ⟨T, fun _ => HEq.rfl⟩

theorem IsArcFamily.comp {L M N : KirbyTangleCat} {Φ : ∀ A, L ⊗ A ⟶ M ⊗ A}
    {Ψ : ∀ A, M ⊗ A ⟶ N ⊗ A} (hΦ : IsArcFamily Φ) (hΨ : IsArcFamily Ψ) :
    IsArcFamily fun A => Φ A ≫ Ψ A := by
  intro j
  obtain ⟨S, hS⟩ := hΦ j
  obtain ⟨T, hT⟩ := hΨ j
  refine ⟨S.comp T, fun k => ?_⟩
  change HEq (homMk (S.realize k) ≫ homMk (T.realize k)) (Φ ⟨j + k⟩ ≫ Ψ ⟨j + k⟩)
  exact comp_heq_comp (congrArg mk (Nat.add_assoc L.ends j k))
    (congrArg mk (Nat.add_assoc M.ends j k)) (congrArg mk (Nat.add_assoc N.ends j k)) (hS k) (hT k)

theorem IsArcFamily.congr {L M : KirbyTangleCat} {Φ Ψ : ∀ A, L ⊗ A ⟶ M ⊗ A}
    (hΦ : IsArcFamily Φ) (h : ∀ A, Φ A = Ψ A) : IsArcFamily Ψ := by
  have e : Φ = Ψ := funext h
  rwa [← e]

theorem homMk_side_realize {l m : ℕ} (f : KirbyDiagram l m) (k : ℕ) :
    homMk ((MarkedStrand.side f (KirbyDiagram.id 0)).realize k) = homMk f ▷ (KirbyTangleCat.mk k) :=
  homMk_sound (KirbyDiagram.TwoDeformation.tensor_zero _)

theorem isArcFamily_whiskerRight {L M : KirbyTangleCat} (f : L ⟶ M) :
    IsArcFamily fun A => f ▷ A := by
  intro j
  obtain ⟨F, rfl⟩ := homMk_surjective f
  refine ⟨MarkedStrand.side (F.tensor (KirbyDiagram.id j)) (KirbyDiagram.id 0), fun k => ?_⟩
  rw [homMk_side_realize]
  exact (whiskerRight_tensor_heq (KirbyTangleCat.mk j) ⟨k⟩ (homMk F)).symm

theorem homMk_ring_realize (l i k : ℕ) :
    HEq (homMk ((MarkedStrand.ring l i 0 0).realize k))
      ((KirbyTangleCat.mk l) ◁ ringAt ⟨i + k⟩) := by
  change HEq ((homMk (strands _) ≫ homMk (((KirbyDiagram.id l).tensor
    (KirbyDiagram.ring (i + k + 0))).tensor (KirbyDiagram.id 0))) ≫ homMk (strands _)) _
  rw [homMk_strands, homMk_strands, homMk_sound (KirbyDiagram.TwoDeformation.tensor_zero _)]
  refine (comp_eqToHom_heq _ _).trans ((eqToHom_comp_heq_iff _ _ _).mpr ?_)
  exact HEq.rfl

/-- A dotted unknot around the marked strand and a bundle on its left. -/
theorem isArcFamily_ring (L P : KirbyTangleCat) :
    IsArcFamily fun A => (α_ L P A).hom ≫ L ◁ ringAt (P ⊗ A) ≫ (α_ L P A).inv := by
  intro j
  obtain ⟨T, hT⟩ := exists_markedStrand_cast (Nat.add_assoc L.ends P.ends j).symm
    (Nat.add_assoc L.ends P.ends j).symm (MarkedStrand.ring L.ends (P.ends + j) 0 0)
  refine ⟨T, fun k => (hT k).trans ((homMk_ring_realize _ _ _).trans ?_)⟩
  simp only [associator_eq, eqToIso.hom, eqToIso.inv]
  refine HEq.trans ?_ ((eqToHom_comp_heq_iff _ _ _).mpr (comp_eqToHom_heq _ _)).symm
  exact whiskerLeft_heq rfl (congrArg mk (Nat.add_assoc _ _ _)) (congrArg mk (Nat.add_assoc _ _ _))
    (by rw [show P.ends + j + k = P.ends + (j + k) from Nat.add_assoc _ _ _]; rfl)

/-- The family after one more parallel. -/
theorem IsArcFamily.shift {L M : KirbyTangleCat} {Φ : ∀ A, L ⊗ A ⟶ M ⊗ A} (hΦ : IsArcFamily Φ)
    (P : KirbyTangleCat) :
    IsArcFamily fun A => (α_ L P A).hom ≫ Φ (P ⊗ A) ≫ (α_ M P A).inv := by
  intro j
  obtain ⟨T, hT⟩ := hΦ (P.ends + j)
  obtain ⟨T', hT'⟩ := exists_markedStrand_cast (Nat.add_assoc L.ends P.ends j).symm
    (Nat.add_assoc M.ends P.ends j).symm T
  refine ⟨T', fun k => (hT' k).trans ((hT k).trans ?_)⟩
  simp only [associator_eq, eqToIso.hom, eqToIso.inv]
  refine HEq.trans ?_ ((eqToHom_comp_heq_iff _ _ _).mpr (comp_eqToHom_heq _ _)).symm
  rw [show P.ends + j + k = P.ends + (j + k) from Nat.add_assoc _ _ _]
  rfl

/-- The marked arc of a family itself. -/
theorem IsArcFamily.exists_markedStrand {L M : KirbyTangleCat} {Φ : ∀ A, L ⊗ A ⟶ M ⊗ A}
    (hΦ : IsArcFamily Φ) : ∃ T : MarkedStrand L.ends 0 M.ends 0,
      ∀ A : KirbyTangleCat, HEq (homMk (T.realize A.ends)) (Φ A) := by
  obtain ⟨T, hT⟩ := hΦ 0
  exact ⟨T, fun A => (hT A.ends).trans (by rw [Nat.zero_add]; rfl)⟩

end Kirby.KirbyTangleCat
