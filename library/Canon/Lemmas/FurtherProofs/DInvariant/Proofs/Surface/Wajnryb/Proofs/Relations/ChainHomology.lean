import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Relations.ModelWords
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.Surface.ChainTransvection

/-!
# The twists of the configuration on first homology

The first homology of the standard surface is free on the classes of the loops round and across
the holes.  In these coordinates the twists of the configuration act as the transvections along
the chain of `Canon.Lemmas.Surface.ChainTransvection`, for every homeomorphism in their classes.

## Main results

* `FurtherProofs.DInvariant.Surface.Wajnryb.IsChainAction.apply_eq_twist`: a chain action on
  abelian values.
* `FurtherProofs.DInvariant.Homeomorph.Induces.map_loopClass`: an induced automorphism on the
  classes of loops.
* `FurtherProofs.DInvariant.Canon.StandardSurface.exists_homologyChart`: the coordinates of first
  homology.
* `FurtherProofs.DInvariant.Canon.StandardSurface.TwistPairs.map_homologyChart`: the twists in
  these coordinates. -/

noncomputable section

open CategoryTheory AlgebraicTopology Function

open Canon.CharacterVariety.HandlebodyDensity

namespace FurtherProofs.DInvariant

/-- An automorphism induced in the identity marking gives the map induced on homology, evaluated
on the class of a loop. -/
theorem Homeomorph.Induces.map_loopClass {X : Type} [TopologicalSpace X] {B₀ : ModuleCat.{0} ℤ}
    (ψ : B₀ ≃ₗ[ℤ] ℤ) {x : X} {f : X ≃ₜ X} {a : MulAut (FundamentalGroup X x)}
    (hf : f.Induces (MonoidHom.id _) a) (z : FundamentalGroup X x) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj B₀).map
        (TopCat.ofHom (f : C(X, X)))).hom (Hurewicz.loopClass ψ x (Additive.ofMul z)) =
      Hurewicz.loopClass ψ x (Additive.ofMul (a z)) := by
  obtain ⟨p, hp⟩ := hf
  rw [Hurewicz.loopClass_map ψ (f : C(X, X)) x (Additive.ofMul z),
    show a z = FundamentalGroup.fundamentalGroupMulEquivOfPath p
      (FundamentalGroup.map (f : C(X, X)) x z) from hp z]
  exact (Hurewicz.loopClass_fundamentalGroupMulEquivOfPath ψ p _).symm

end FurtherProofs.DInvariant

namespace FurtherProofs.DInvariant.Surface.Wajnryb

open _root_.Surface.Wajnryb

open Surface.Chain

/-- **A chain action on abelian values.**  If a homomorphism to the standard module takes the
loops round and across to their classes, and homomorphisms agreeing on these loops are equal,
then every twist of a chain action becomes the transvection along its class. -/
theorem IsChainAction.apply_eq_twist {π : Type*} [Group π] {g : ℕ} {P : Tuple π}
    {a : ℕ → MulAut π} (h : IsChainAction g P a) {R : Type*} [CommRing R]
    (Φ : π →* Multiplicative (Fin g ⊕ Fin g → R))
    (hx : ∀ l < g, Φ (P.x l) = Multiplicative.ofAdd (round R g l))
    (hs : ∀ l < g, Φ (P.s l) = Multiplicative.ofAdd (across R g l))
    (hext : ∀ f f' : π →* Multiplicative (Fin g ⊕ Fin g → R),
      (∀ l < g, f (P.x l) = f' (P.x l)) → (∀ l < g, f (P.s l) = f' (P.s l)) → f = f')
    (hg : 2 ≤ g) {i : ℕ} (hi : i ≤ 2 * g) (z : π) :
    (Φ (a i z)).toAdd = twist R g i (Φ z).toAdd := by
  have htop : (Φ (P.s g)).toAdd = across R g g := by
    rw [h.s_top, map_one, toAdd_one, across_eq_zero le_rfl]
  have hs' : ∀ l ≤ g, (Φ (P.s l)).toAdd = across R g l := fun l hl => by
    rcases hl.lt_or_eq with hl | rfl
    · rw [hs l hl, toAdd_ofAdd]
    · exact htop
  let T : Multiplicative (Fin g ⊕ Fin g → R) →* Multiplicative (Fin g ⊕ Fin g → R) :=
    AddMonoidHom.toMultiplicative (twist R g i).toLinearMap.toAddMonoidHom
  suffices e : Φ.comp (a i).toMonoidHom = T.comp Φ by
    exact congrArg Multiplicative.toAdd (DFunLike.congr_fun e z)
  obtain rfl | ⟨k, rfl | rfl⟩ : i = 0 ∨ ∃ k, i = 2 * k + 1 ∨ i = 2 * k + 2 := by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · exact .inl h0
    · exact .inr ⟨(i - 1) / 2, by omega⟩
  · refine hext _ _ (fun l hl => ?_) fun l hl => ?_ <;>
      refine Multiplicative.toAdd.injective ?_ <;>
      show (Φ (a 0 _)).toAdd = twist R g 0 (Φ _).toAdd <;>
      rw [twist_apply, show vector R g 0 = round R g 0 + round R g 1 from rfl, map_add,
        LinearMap.add_apply]
    · have hg : 0 < g := by omega
      rw [hx l hl, toAdd_ofAdd, form_round_round, form_round_round, add_zero, zero_smul, add_zero,
        h.zero_x l hl]
      split_ifs <;> simp [hx l hl]
      abel
    · rw [hs l hl, toAdd_ofAdd, h.zero_s l hl]
      rcases lt_or_ge l 2 with h2 | h2
      · rw [if_pos h2]
        have hl01 : l = 0 ∨ l = 1 := by omega
        obtain rfl | rfl := hl01 <;>
          simp [hs _ hl, hx 0 (show 0 < g by omega), hx 1 (show 1 < g by omega),
            form_round_across (show 0 < g by omega), form_round_across (show 1 < g by omega)]
      · rw [if_neg (by omega), hs l hl, toAdd_ofAdd, form_round_across (show 0 < g by omega),
          form_round_across (show 1 < g by omega), if_neg (by omega), if_neg (by omega)]
        simp
  · have hk : k < g := by omega
    refine hext _ _ (fun l hl => ?_) fun l hl => ?_ <;>
      refine Multiplicative.toAdd.injective ?_ <;>
      show (Φ (a (2 * k + 1) _)).toAdd = twist R g (2 * k + 1) (Φ _).toAdd <;>
      rw [twist_apply, vector_odd]
    · rw [h.odd_x k hk l hl, hx l hl, toAdd_ofAdd, form_round_round, zero_smul, add_zero]
    · rw [h.odd_s k hk l hl, hs l hl, toAdd_ofAdd, form_round_across hk]
      rcases eq_or_ne l k with rfl | hne
      · simp [hs l hl, hx l hl]
      · simp [hs l hl, hne, hne.symm]
  · have hk : k < g := by omega
    refine hext _ _ (fun l hl => ?_) fun l hl => ?_ <;>
      refine Multiplicative.toAdd.injective ?_ <;>
      show (Φ (a (2 * k + 2) _)).toAdd = twist R g (2 * k + 2) (Φ _).toAdd <;>
      rw [twist_apply, vector_even, map_sub, LinearMap.sub_apply]
    · rw [h.even_x k hk l hl, hx l hl, toAdd_ofAdd, form_across_round _ hl,
        form_across_round _ hl]
      rcases eq_or_ne l k with rfl | hne
      · simp [hx l hl, hs' l hl.le, hs' (l + 1) hl]
        abel
      · rcases eq_or_ne l (k + 1) with rfl | hne'
        · simp [hx _ hl, hs' k hk.le, hs' (k + 1) hk]
          abel
        · simp [hx l hl, hne, hne']
    · rw [h.even_s k hk l hl, hs l hl, toAdd_ofAdd, form_across_across, form_across_across]
      simp

end FurtherProofs.DInvariant.Surface.Wajnryb

namespace FurtherProofs.DInvariant.Canon.StandardSurface

open _root_.Canon.StandardSurface

open FurtherProofs.DInvariant

open Canon.HandlebodyProfile

open _root_.Surface.Chain

variable {g : ℕ}

/-- **The coordinates of first homology.**  There are a homomorphism `Φ` from the loops of the
standard surface and an isomorphism `e` from the standard module to first homology with
`Φ (x l) = round l`, `Φ (s l) = across l` and `e (Φ z)` the class of `z`. -/
theorem exists_homologyChart {B₀ : ModuleCat.{0} ℤ} (ψ : B₀ ≃ₗ[ℤ] ℤ) :
    ∃ (Φ : LoopGroup g →* Multiplicative (Fin g ⊕ Fin g → ℤ))
      (e : (Fin g ⊕ Fin g → ℤ) ≃+
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj B₀).obj (TopCat.of (Surface g))),
      (∀ l < g, Φ ((loops g).x l) = Multiplicative.ofAdd (_root_.Surface.Chain.round ℤ g l) ∧
        Φ ((loops g).s l) = Multiplicative.ofAdd (across ℤ g l)) ∧
      ∀ z, Hurewicz.loopClass ψ (base g) (Additive.ofMul z) = e (Φ z).toAdd := by
  obtain ⟨Φ, hΦ⟩ := exists_commHom (g := g) (fun l => Multiplicative.ofAdd (_root_.Surface.Chain.round ℤ g l))
    fun l => Multiplicative.ofAdd (across ℤ g l)
  let cl := Hurewicz.loopClass ψ (base g)
  let L : (Fin g ⊕ Fin g → ℤ) →+
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj B₀).obj (TopCat.of (Surface g)) :=
    ∑ j : Fin g ⊕ Fin g, (zmultiplesHom _ (cl (Additive.ofMul
      (j.elim (fun l : Fin g => (loops g).x l) fun l : Fin g => (loops g).s l)))).comp
        (Pi.evalAddMonoidHom _ j)
  have hL : ∀ v, L v = ∑ j : Fin g ⊕ Fin g, v j • cl (Additive.ofMul
      (j.elim (fun l : Fin g => (loops g).x l) fun l : Fin g => (loops g).s l)) := fun v => by
    simp [L, AddMonoidHom.finsetSum_apply]
  have key : ∀ z, cl (Additive.ofMul z) = L (Φ z).toAdd := by
    have : (AddMonoidHom.toMultiplicativeRight cl) =
        (AddMonoidHom.toMultiplicative L).comp Φ := by
      refine commHom_ext (fun l hl => ?_) fun l hl => ?_ <;>
        refine Multiplicative.toAdd.injective ?_
      · show cl (Additive.ofMul _) = L (Φ _).toAdd
        rw [(hΦ l hl).1, toAdd_ofAdd, hL, Finset.sum_eq_single (Sum.inl ⟨l, hl⟩)]
        · simp [_root_.Surface.Chain.round]
        · rintro (j | j) - hne
          · simp [_root_.Surface.Chain.round, show (j : ℕ) ≠ l from fun e => hne (by simp [Fin.ext_iff, e])]
          · simp [_root_.Surface.Chain.round]
        · simp
      · show cl (Additive.ofMul _) = L (Φ _).toAdd
        rw [(hΦ l hl).2, toAdd_ofAdd, hL, Finset.sum_eq_single (Sum.inr ⟨l, hl⟩)]
        · simp [_root_.Surface.Chain.across]
        · rintro (j | j) - hne
          · simp [_root_.Surface.Chain.across]
          · simp [_root_.Surface.Chain.across,
              show (j : ℕ) ≠ l from fun e => hne (by simp [Fin.ext_iff, e])]
        · simp
    exact fun z => congrArg Multiplicative.toAdd (DFunLike.congr_fun this z)
  have hsurj : ∀ v, ∃ z, (Φ z).toAdd = v := by
    intro v
    have hv : v ∈ Submodule.span ℤ ((fun i => vector ℤ g i) '' Set.Icc 1 (2 * g)) := by
      simp [span_vector]
    let S : AddSubgroup (Fin g ⊕ Fin g → ℤ) := (MonoidHom.toAdditiveLeft Φ).range
    suffices Submodule.span ℤ ((fun i => vector ℤ g i) '' Set.Icc 1 (2 * g)) ≤
        S.toIntSubmodule by
      obtain ⟨z, hz⟩ := this hv
      exact ⟨z.toMul, hz⟩
    have hx : ∀ l < g, _root_.Surface.Chain.round ℤ g l ∈ S := fun l hl =>
      ⟨Additive.ofMul ((loops g).x l), congrArg Multiplicative.toAdd (hΦ l hl).1⟩
    have hs : ∀ l ≤ g, across ℤ g l ∈ S := fun l hl => by
      rcases hl.lt_or_eq with hl | rfl
      · exact ⟨Additive.ofMul ((loops g).s l), congrArg Multiplicative.toAdd (hΦ l hl).2⟩
      · rw [across_eq_zero le_rfl]
        exact S.zero_mem
    rintro v hv
    refine Submodule.span_le.2 ?_ hv
    rintro _ ⟨i, ⟨h1, h2⟩, rfl⟩
    obtain ⟨k, rfl | rfl⟩ : ∃ k, i = 2 * k + 1 ∨ i = 2 * k + 2 := ⟨(i - 1) / 2, by omega⟩
    · show vector ℤ g (2 * k + 1) ∈ S
      rw [vector_odd]
      exact hx k (by omega)
    · show vector ℤ g (2 * k + 2) ∈ S
      rw [vector_even]
      exact S.sub_mem (hs _ (by omega)) (hs _ (by omega))
  refine ⟨Φ, AddEquiv.ofBijective L ⟨?_, fun c => ?_⟩, hΦ, key⟩
  · refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
    obtain ⟨z, rfl⟩ := hsurj v
    rw [← key, Hurewicz.loopClass_eq_zero_iff] at hv
    exact congrArg Multiplicative.toAdd (MonoidHom.mem_ker.1
      (Abelianization.commutator_subset_ker Φ hv))
  · obtain ⟨z, rfl⟩ := Hurewicz.loopClass_surjective ψ (base g) c
    exact ⟨_, (key z.toMul).symm⟩

namespace TwistPairs

variable (D : TwistPairs g)

/-- **The twists on first homology.**  In the coordinates of first homology every homeomorphism
in the class of the `i`-th twist acts as the transvection along the `i`-th class of the chain. -/
theorem map_homologyChart {B₀ : ModuleCat.{0} ℤ} (ψ : B₀ ≃ₗ[ℤ] ℤ)
    {Φ : LoopGroup g →* Multiplicative (Fin g ⊕ Fin g → ℤ)}
    {e : (Fin g ⊕ Fin g → ℤ) ≃+
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj B₀).obj (TopCat.of (Surface g))}
    (hΦ : ∀ l < g, Φ ((loops g).x l) = Multiplicative.ofAdd (_root_.Surface.Chain.round ℤ g l) ∧
      Φ ((loops g).s l) = Multiplicative.ofAdd (across ℤ g l))
    (he : ∀ z, Hurewicz.loopClass ψ (base g) (Additive.ofMul z) = e (Φ z).toAdd)
    (hg : 2 ≤ g) {i : ℕ} (hi : i ≤ 2 * g) {f : _root_.Surface.homeoGroup (leftOrientation g) (∅ : Set (Surface g))}
    (hf : QuotientGroup.mk f = D.twist i) (v : Fin g ⊕ Fin g → ℤ) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj B₀).map
        (TopCat.ofHom ((f : Surface g ≃ₜ Surface g) : C(Surface g, Surface g)))).hom (e v) =
      e (_root_.Surface.Chain.twist ℤ g i v) := by
  obtain ⟨z, hz⟩ := Hurewicz.loopClass_surjective ψ (base g) (e v)
  have hv : v = (Φ z.toMul).toAdd := e.injective (hz.symm.trans (he z.toMul))
  obtain ⟨H⟩ := Homeomorph.mem_isotopicToOne.1 (QuotientGroup.eq.1 hf.symm)
  have hhom : ContinuousMap.Homotopic
      ((((D.pair i).1.1⁻¹ * f : _root_.Surface.homeoGroup (leftOrientation g)
        (∅ : Set (Surface g))) : Surface g ≃ₜ Surface g) : C(Surface g, Surface g))
      (ContinuousMap.id (Surface g)) := ⟨H.toHomotopy⟩
  have hind : (f : Surface g ≃ₜ Surface g).Induces (MonoidHom.id _) (pairAut g (D.pair i)) := by
    refine Homeomorph.Induces.of_homotopic (D.pair i).2 ?_
    have h := (ContinuousMap.Homotopic.refl
      (((D.pair i).1.1 : Surface g ≃ₜ Surface g) : C(Surface g, Surface g))).comp hhom
    convert h using 1
    · ext y
      simp
    · ext y
      simp
  rw [hv, ← he, Homeomorph.Induces.map_loopClass ψ hind, he]
  exact congrArg e (D.isChainAction.apply_eq_twist Φ (fun l hl => (hΦ l hl).1)
    (fun l hl => (hΦ l hl).2) (fun f f' hx hs => commHom_ext hx hs) hg hi _)

end TwistPairs

end FurtherProofs.DInvariant.Canon.StandardSurface
