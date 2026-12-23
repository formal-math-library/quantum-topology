import Canon.HomologyCylinder.Equivalence
import Canon.HomologyCylinder.Johnson
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.HomologyCylinder.JohnsonHom
import Canon.Lemmas.HomologyCylinder.Stallings

/-!
# The Johnson filtration of the monoid of homology cylinders

Suppose that both embeddings of every homology cylinder are bijective on the nilpotent quotients
of the fundamental groups and that the classes form a monoid under the product. Then the
automorphisms `ρ k = (i₋)⁻¹ ∘ i₊` of the quotients are homomorphisms on the monoid, equal to the
action of the mapping class on mapping cylinders, their kernels are the terms of the Johnson
filtration, and the Johnson homomorphisms are additive on the terms with the next term as kernel.

## Main results

* `HomologyCylinder.piPlus_eq_piMinus_comp_piMap`: the ends of a mapping cylinder.
* `HomologyCylinder.exists_johnsonFiltration`: the representations, filtration and homomorphisms.
-/

noncomputable section

open AlgebraicTopology Set

namespace Group

variable {F G H : Type*} [Group F] [Group G] [Group H]

/-- The induced map of a composite is the composite of the induced maps. -/
theorem map_lowerCentralQuotient_comp (p : H →* G) (q : F →* H) (k : ℕ)
    (x : F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) :
    (QuotientGroup.map _ _ (p.comp q) (Group.lowerCentralSeries_le_comap _ k)) x =
      QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap _ k) ((QuotientGroup.map _ _ q
          (Group.lowerCentralSeries_le_comap _ k)) x) := by
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective x
  rfl

end Group

namespace HomologyCylinder

open Surface.OneBoundary

variable {g : ℕ} {S : Surface.OneBoundary g}

/-- Maps of the carrier of a cylinder that carry the ends of it to given maps carry their maps of
fundamental groups to those of the given maps. -/
theorem mapOfEq_comp_piPlus {Z : Type} [TopologicalSpace Z] (M : HomologyCylinder S)
    (j : C(M.carrier, Z)) (f : C(S.carrier, Z)) (hf : ∀ x, j (M.plus x) = f x) {z : Z}
    (hz : j (M.plus S.basepoint) = z) (hz' : f S.basepoint = z) :
    (FundamentalGroup.mapOfEq j hz).comp M.piPlus = FundamentalGroup.mapOfEq f hz' := by
  obtain rfl : j.comp M.plus = f := ContinuousMap.ext hf
  rw [piPlus, ← FundamentalGroup.mapOfEq_rfl M.plus S.basepoint]
  exact FundamentalGroup.mapOfEq_comp M.plus j rfl hz hz'

/-- The same for the bottom end. -/
theorem mapOfEq_comp_piMinus {Z : Type} [TopologicalSpace Z] (M : HomologyCylinder S)
    (j : C(M.carrier, Z)) (f : C(S.carrier, Z)) (hf : ∀ x, j (M.minus x) = f x) {z : Z}
    (hz : j (M.plus S.basepoint) = z) (hz' : f S.basepoint = z) :
    (FundamentalGroup.mapOfEq j hz).comp M.piMinus = FundamentalGroup.mapOfEq f hz' := by
  obtain rfl : j.comp M.minus = f := ContinuousMap.ext hf
  exact FundamentalGroup.mapOfEq_comp M.minus j _ hz hz'

/-- The bottom end of a mapping cylinder, composed with the mapping class, is the top end. -/
theorem piPlus_eq_piMinus_comp_piMap {φ : S.homeoGroup} {M : HomologyCylinder S}
    (h : IsMappingCylinder φ M) : M.piPlus = M.piMinus.comp (S.piMap
        (QuotientGroup.mk φ)).1.toMonoidHom := by
  obtain ⟨q, -, hq, hplus, hminus⟩ := h
  let f : C(S.carrier, S.carrier) := ((φ : S.carrier ≃ₜ S.carrier) : C(S.carrier, S.carrier))
  have hf : f S.basepoint = S.basepoint := φ.2.1 S.basepoint S.basepoint_mem
  have hmb := (M.eq_on_boundary S.basepoint S.basepoint_mem).symm
  have hmf : (M.minus.comp f) S.basepoint = M.plus S.basepoint :=
    (congrArg M.minus hf).trans hmb
  rw [piMinus, show (S.piMap (QuotientGroup.mk φ)).1.toMonoidHom = S.loopMap φ from rfl,
    Surface.OneBoundary.loopMap, FundamentalGroup.mapOfEq_comp f M.minus hf hmb hmf,
    piPlus, ← FundamentalGroup.mapOfEq_rfl M.plus S.basepoint]
  refine FundamentalGroup.mapOfEq_eq_of_homotopicRel ?_ rfl hmf
  refine ContinuousMap.HomotopicRel.symm ⟨{
    toFun := fun p => q (f p.2, p.1)
    continuous_toFun := by fun_prop
    map_zero_left := fun x => (hminus (f x)).symm
    map_one_left := fun x => (hplus x).symm
    prop' := ?_ }⟩
  rintro t x rfl
  show q (f S.basepoint, t) = M.minus (f S.basepoint)
  rw [hminus, hf]
  exact (hq _ _ _ _).2 ⟨rfl, Or.inr S.basepoint_mem⟩

/-- From a monoid structure on the classes given by the product and a homomorphism given by
mapping cylinders, and bijectivity on nilpotent quotients: the representations, the filtration and
the Johnson homomorphisms. -/
theorem exists_johnsonFiltration
    (hbij : ∀ (M : HomologyCylinder S) (k : ℕ),
      Function.Bijective (QuotientGroup.map _ _ M.piPlus (Group.lowerCentralSeries_le_comap _ k)) ∧
      Function.Bijective (QuotientGroup.map _ _ M.piMinus (Group.lowerCentralSeries_le_comap _ k)))
    [Monoid (Classes S)] (c : S.MappingClassGroup →* Classes S)
    (hex : ∀ M N : HomologyCylinder S, ∃ P, IsProduct N M P)
    (hmul : ∀ M N P : HomologyCylinder S, IsProduct N M P →
      (⟦M⟧ : Classes S) * ⟦N⟧ = (⟦P⟧ : Classes S))
    (hexc : ∀ φ : S.homeoGroup, ∃ M, IsMappingCylinder φ M)
    (hone : ∀ M : HomologyCylinder S, IsMappingCylinder 1 M → (⟦M⟧ : Classes S) = 1)
    (hc : ∀ (φ : S.homeoGroup) (M : HomologyCylinder S), IsMappingCylinder φ M →
      c (QuotientGroup.mk φ) = (⟦M⟧ : Classes S)) :
    ∃ (ρ : ∀ k : ℕ, Classes S →* MulAut (FundamentalGroup S.carrier S.basepoint ⧸
          (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries k))
      (C : ℕ → Submonoid (Classes S)),
      (∀ (M : HomologyCylinder S) (k : ℕ) (x : FundamentalGroup S.carrier S.basepoint ⧸
          (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries k),
        QuotientGroup.map _ _ M.piMinus (Group.lowerCentralSeries_le_comap _ k) (ρ k ⟦M⟧ x) =
          QuotientGroup.map _ _ M.piPlus (Group.lowerCentralSeries_le_comap _ k) x) ∧
      (∀ (φ : S.homeoGroup) (k : ℕ) (x : FundamentalGroup S.carrier S.basepoint ⧸
          (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries k),
        ρ k (c (QuotientGroup.mk φ)) x = QuotientGroup.map _ _ (S.piMap
            (QuotientGroup.mk φ)).1.toMonoidHom (Group.lowerCentralSeries_le_comap _ k) x) ∧
      (∀ (M : HomologyCylinder S) (k : ℕ),
        (⟦M⟧ ∈ C k ↔ M.InJohnsonTerm (k + 1)) ∧ (⟦M⟧ ∈ C k ↔ ρ k ⟦M⟧ = 1)) ∧
      C 0 = ⊤ ∧ Antitone C ∧
      (∀ (φ : S.homeoGroup) (k : ℕ), c (QuotientGroup.mk φ) ∈ C k ↔ S.InJohnsonTerm k φ) ∧
      ∀ k, 1 ≤ k →
        ∃ τ : C k → (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
          Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k),
        (∀ (M : HomologyCylinder S) (h : ⟦M⟧ ∈ C k),
          S.IsJohnsonPair M.piMinus M.piPlus k (τ ⟨⟦M⟧, h⟩) ∧
          ∀ τ', S.IsJohnsonPair M.piMinus M.piPlus k τ' → τ' = τ ⟨⟦M⟧, h⟩) ∧
        (∀ (a b : C k) (x : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier)),
          (τ (a * b) x).toMul = (τ a x).toMul * (τ b x).toMul) ∧
        (∀ a : C k, τ a = 0 ↔ (a : Classes S) ∈ C (k + 1)) ∧
        ∀ (φ : S.homeoGroup) (h : c (QuotientGroup.mk φ) ∈ C k),
          S.IsJohnsonPair (MonoidHom.id (FundamentalGroup S.carrier S.basepoint)) (S.piMap
              (QuotientGroup.mk φ)).1.toMonoidHom k
            (τ ⟨c (QuotientGroup.mk φ), h⟩) := by
  -- the transition automorphism of one cylinder
  have hρ₀ : ∀ (k : ℕ) (M : HomologyCylinder S),
      ∃ r : MulAut (FundamentalGroup S.carrier S.basepoint ⧸
        (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries k),
      ∀ x, QuotientGroup.map _ _ M.piMinus (Group.lowerCentralSeries_le_comap _ k) (r x) =
        QuotientGroup.map _ _ M.piPlus (Group.lowerCentralSeries_le_comap _ k) x := fun k M =>
    ⟨(MulEquiv.ofBijective _ (hbij M k).1).trans (MulEquiv.ofBijective _ (hbij M k).2).symm,
      fun x => (MulEquiv.ofBijective _ (hbij M k).2).apply_symm_apply _⟩
  choose r hr using hρ₀
  have huniq : ∀ (k : ℕ) (M : HomologyCylinder S)
      (r' : MulAut (FundamentalGroup S.carrier S.basepoint ⧸
        (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries k)),
      (∀ x, QuotientGroup.map _ _ M.piMinus (Group.lowerCentralSeries_le_comap _ k) (r' x) =
        QuotientGroup.map _ _ M.piPlus
            (Group.lowerCentralSeries_le_comap _ k) x) → r k M = r' := fun k M r' h =>
    MulEquiv.ext fun x => (hbij M k).2.1 ((hr k M x).trans (h x).symm)
  have hwd : ∀ (k : ℕ) (M N : HomologyCylinder S), M ≈ N → r k M = r k N := by
    rintro k M N ⟨h, hp, hm, -⟩
    refine (huniq k N _ fun x => ?_).symm
    have ep : (FundamentalGroup.mapOfEq (h : C(M.carrier, N.carrier)) (hp S.basepoint)).comp
        M.piPlus = N.piPlus :=
      (mapOfEq_comp_piPlus M _ N.plus hp (hp _) rfl).trans (FundamentalGroup.mapOfEq_rfl _ _)
    have em : (FundamentalGroup.mapOfEq (h : C(M.carrier, N.carrier)) (hp S.basepoint)).comp
        M.piMinus = N.piMinus := mapOfEq_comp_piMinus M _ N.minus hm (hp _) _
    rw [← ep, ← em, Group.map_lowerCentralQuotient_comp, hr,
      ← Group.map_lowerCentralQuotient_comp]
  have hprod : ∀ (k : ℕ) (M N P : HomologyCylinder S), IsProduct N M P →
      r k P = r k M * r k N := by
    rintro k M N P ⟨jM, jN, -, -, -, hglue, -, hm, hp⟩
    refine huniq k P _ fun x => ?_
    have hzM : jM (M.plus S.basepoint) = P.plus S.basepoint := by
      rw [hglue, hp, ← N.eq_on_boundary _ S.basepoint_mem]
    have hzN : jN (N.plus S.basepoint) = P.plus S.basepoint := (hp _).symm
    have ep : (FundamentalGroup.mapOfEq jN hzN).comp N.piPlus = P.piPlus :=
      (mapOfEq_comp_piPlus N jN P.plus (fun x => (hp x).symm) hzN rfl).trans
        (FundamentalGroup.mapOfEq_rfl _ _)
    have em : (FundamentalGroup.mapOfEq jM hzM).comp M.piMinus = P.piMinus :=
      mapOfEq_comp_piMinus M jM P.minus (fun x => (hm x).symm) hzM _
    have eg : (FundamentalGroup.mapOfEq jM hzM).comp M.piPlus =
        (FundamentalGroup.mapOfEq jN hzN).comp N.piMinus :=
      (mapOfEq_comp_piPlus M jM (jM.comp M.plus) (fun _ => rfl) hzM hzM).trans
        (mapOfEq_comp_piMinus N jN (jM.comp M.plus) (fun x => (hglue x).symm) hzN hzM).symm
    rw [← em, ← ep, Group.map_lowerCentralQuotient_comp, MulAut.mul_apply, hr,
      ← Group.map_lowerCentralQuotient_comp, eg, Group.map_lowerCentralQuotient_comp, hr,
      ← Group.map_lowerCentralQuotient_comp]
  have hcyl : ∀ (k : ℕ) (φ : S.homeoGroup) (M : HomologyCylinder S), IsMappingCylinder φ M →
      ∀ x, r k M x = QuotientGroup.map _ _ (S.piMap (QuotientGroup.mk φ)).1.toMonoidHom
          (Group.lowerCentralSeries_le_comap _ k) x := fun k φ M h x =>
    (hbij M k).2.1 (by
      rw [hr, ← Group.map_lowerCentralQuotient_comp, ← piPlus_eq_piMinus_comp_piMap h])
  let R : ∀ k : ℕ, Classes S →* MulAut (FundamentalGroup S.carrier S.basepoint ⧸
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries k) := fun k =>
    { toFun := Quotient.lift (r k) (hwd k)
      map_one' := by
        obtain ⟨M, hM⟩ := hexc 1
        rw [← hone M hM]
        change r k M = 1
        refine MulEquiv.ext fun x => ?_
        rw [hcyl k 1 M hM]
        obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective x
        have h1 : S.loopMap 1 w = w := DFunLike.congr_fun S.loopMap_one w
        exact congrArg QuotientGroup.mk h1
      map_mul' := fun a b => Quotient.inductionOn₂ a b fun M N => by
        obtain ⟨P, hP⟩ := hex M N
        rw [hmul M N P hP]
        exact hprod k M N P hP }
  have hR : ∀ (k : ℕ) (M : HomologyCylinder S), R k ⟦M⟧ = r k M := fun k M => rfl
  have hRc : ∀ (φ : S.homeoGroup) (k : ℕ) x, R k (c (QuotientGroup.mk φ)) x =
      QuotientGroup.map _ _ (S.piMap (QuotientGroup.mk φ)).1.toMonoidHom
          (Group.lowerCentralSeries_le_comap _ k) x := fun φ k x => by
    obtain ⟨M, hM⟩ := hexc φ
    rw [hc φ M hM, hR, hcyl k φ M hM]
  have hterm : ∀ (M : HomologyCylinder S) (k : ℕ),
      ⟦M⟧ ∈ MonoidHom.mker (R k) ↔ M.InJohnsonTerm (k + 1) := fun M k => by
    rw [MonoidHom.mem_mker, hR]
    change r k M = 1 ↔
      QuotientGroup.map _ _ M.piPlus (Group.lowerCentralSeries_le_comap _ k) =
          QuotientGroup.map _ _ M.piMinus (Group.lowerCentralSeries_le_comap _ k)
    refine ⟨fun h => MonoidHom.ext fun x => ?_, fun h => huniq k M 1 fun x => ?_⟩
    · rw [← hr k M x, h]
      rfl
    · exact (DFunLike.congr_fun h x).symm
  refine ⟨R, fun k => MonoidHom.mker (R k), fun M k x => hr k M x, hRc,
    fun M k => ⟨hterm M k, MonoidHom.mem_mker⟩, ?_, fun i j hij a ha => ?_, fun φ k => ?_,
    fun k hk => ?_⟩
  · refine eq_top_iff.2 fun a _ => MonoidHom.mem_mker.2 (MulEquiv.ext fun x => ?_)
    have : Subsingleton (FundamentalGroup S.carrier S.basepoint ⧸
        (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries 0) :=
      QuotientGroup.subsingleton_quotient_top
    exact Subsingleton.elim _ _
  · induction a using Quotient.inductionOn with
    | _ M =>
      exact (hterm M i).2 (Group.map_lowerCentralQuotient_eq_of_le hij ((hterm M j).1 ha))
  · rw [MonoidHom.mem_mker]
    exact ⟨fun h => MonoidHom.ext fun x => (hRc φ k x).symm.trans (by rw [h]; rfl),
      fun h => MulEquiv.ext fun x => (hRc φ k x).trans (DFunLike.congr_fun h x)⟩
  -- the Johnson homomorphisms
  have hiff : ∀ (M : HomologyCylinder S) (τ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
      Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k)),
      S.IsJohnsonPair M.piMinus M.piPlus k τ ↔ ∀ x, (τ (S.homologyClass x)).toMul.1 *
        QuotientGroup.mk x = R (k + 1) ⟦M⟧ (QuotientGroup.mk x) := fun M τ => by
    refine forall_congr' fun x => ?_
    rw [hR, ← hr (k + 1) M (QuotientGroup.mk x)]
    exact (hbij M (k + 1)).2.1.eq_iff
  have hτ : ∀ a : MonoidHom.mker (R k),
      ∃ τ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
        Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k),
      ∀ x, (τ (S.homologyClass x)).toMul.1 * QuotientGroup.mk x =
        R (k + 1) a.1 (QuotientGroup.mk x) := by
    rintro ⟨a, ha⟩
    induction a using Quotient.inductionOn with
    | _ M =>
      obtain ⟨τ, hτ⟩ := exists_isJohnsonPair (hbij M k).2.1 (hbij M (k + 1)).2
        ((hterm M k).1 ha).symm
      exact ⟨τ, (hiff M τ).1 hτ⟩
  choose τ hτ using hτ
  refine ⟨τ, fun M h => ⟨(hiff M _).2 (hτ ⟨⟦M⟧, h⟩), fun τ' h' =>
    IsJohnsonPair.eq (hbij M (k + 1)).2.1 h' ((hiff M _).2 (hτ ⟨⟦M⟧, h⟩))⟩, fun a b y => ?_,
    fun a => ?_, fun φ h x => ?_⟩
  · obtain ⟨x, rfl⟩ := S.homologyClass_surjective y
    apply Subtype.ext
    have hfix : ∀ u : Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k,
        R (k + 1) a.1 u.1 = u.1 := by
      obtain ⟨a, ha⟩ := a
      induction a using Quotient.inductionOn with
      | _ M =>
        exact fun u => (hbij M (k + 1)).2.1 ((hr (k + 1) M u.1).trans
          (((hiff M _).2 (hτ ⟨⟦M⟧, ha⟩)).map_lowerCentralPiece hk u))
    have e := hτ (a * b) x
    rw [Submonoid.coe_mul, map_mul, MulAut.mul_apply, ← hτ b x, map_mul, hfix, ← hτ a x,
      ← mul_assoc, mul_left_inj] at e
    rw [Subgroup.coe_mul, e]
    exact (Subgroup.mem_center_iff.1 (Group.lowerCentralPiece_le_center k
      (τ b (S.homologyClass x)).toMul.2) _).symm
  · rw [MonoidHom.mem_mker]
    constructor
    · intro h0
      refine MulEquiv.ext fun z => ?_
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
      rw [← hτ a x, h0, AddMonoidHom.zero_apply, toMul_zero, OneMemClass.coe_one, one_mul]
      rfl
    · intro h0
      refine AddMonoidHom.ext fun y => ?_
      obtain ⟨x, rfl⟩ := S.homologyClass_surjective y
      have e := hτ a x
      rw [h0, MulAut.one_apply, mul_eq_right] at e
      exact Additive.toMul.injective (Subtype.ext e)
  · refine Eq.trans ?_ (((hτ ⟨_, h⟩ x).trans (hRc φ (k + 1) _)))
    exact DFunLike.congr_fun (QuotientGroup.map_id _) _

end HomologyCylinder

end
