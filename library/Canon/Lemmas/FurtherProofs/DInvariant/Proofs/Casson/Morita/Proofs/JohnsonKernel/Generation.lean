import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Casson.Morita.Proofs.JohnsonKernel.ChainLifts
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Relations.ModelWords
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Stabiliser.ModelGeneration

/-!
# Generation of the stabiliser of the surface word

With `V i = x 0 * ⋯ * x (i - 1)` the generators `V i * s i * (V i)⁻¹`, `V i * x i * (V i)⁻¹` of
the loops of the standard surface are a marking in which the surface word is the relation.  The
twists along Wajnryb's configuration generate the mapping class group, so a group of automorphisms
fixing the surface word that contains those inner modulo the word and a lift of each twist is
everything.

## Main results

* `FurtherProofs.DInvariant.FiniteTypeFoundations.JohnsonKernel.eq_top_of_isChainAction`
-/

open Set Function

open scoped Manifold ContDiff

open FundamentalGroup (fundamentalGroupMulEquivOfPath)

open Canon.CharacterVariety.HandlebodyDensity

open FurtherProofs.DInvariant.Canon.StandardSurface (LoopGroup closedOriented pairGroup pairAut
  pairClass)
open Canon.StandardSurface (loops)

noncomputable section

namespace FurtherProofs.DInvariant.FiniteTypeFoundations.JohnsonKernel

open FurtherProofs.DInvariant

open FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore (Aut sideEquiv map_orientableWord
  comap_normalClosure_singleton)

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer genA genB)

variable {g : ℕ}

variable (g) in
/-- The marking of the standard surface by its standard generators. -/
def loopMarking : FreeGroup (Fin g ⊕ Fin g) →* LoopGroup g :=
  FreeGroup.lift fun u => (loops g).standard g ((sideEquiv g).symm u)

/-- The tuple of the word goes to the loops. -/
theorem loopMarking_wordTuple {l : ℕ} (hl : l < g) :
    loopMarking g ((wordTuple g).x l) = (loops g).x l ∧
      loopMarking g ((wordTuple g).s l) = (loops g).s l := by
  have h : (wordTuple g).map (loopMarking g) = ofStandard g ((loops g).standard g) := by
    rw [wordTuple, ofStandard_map]
    congr 1
    funext j
    simp [loopMarking]
  exact ⟨(congrFun (congrArg Tuple.x h) l).trans ((ofStandard_standard g _).1 l hl),
    (congrFun (congrArg Tuple.s h) l).trans ((ofStandard_standard g _).2 l hl)⟩

/-- Homomorphisms agree if they agree on the loops of the tuple of the word. -/
theorem hom_ext_wordTuple {H : Type*} [Group H] {f f' : FreeGroup (Fin g ⊕ Fin g) →* H}
    (hx : ∀ l < g, f ((wordTuple g).x l) = f' ((wordTuple g).x l))
    (hs : ∀ l < g, f ((wordTuple g).s l) = f' ((wordTuple g).s l)) : f = f' := by
  refine FreeGroup.ext_hom _ _ fun u => ?_
  obtain ⟨j, rfl⟩ := (sideEquiv g).surjective u
  have h := congrFun (standard_ofStandard g fun j => FreeGroup.of (sideEquiv g j)) j
  rw [← h]
  have e := congrFun (Tuple.standard_congr (P := (wordTuple g).map f)
    (P' := (wordTuple g).map f') hx hs) j
  rwa [Tuple.standard_map, Tuple.standard_map] at e

/-- The marking is onto, and its kernel is the normal closure of the surface word. -/
theorem loopMarking_surjective_ker :
    Surjective (loopMarking g) ∧
      (loopMarking g).ker = Subgroup.normalClosure {Surface.surfaceRelator g} := by
  let σ := FreeGroup.freeGroupCongr (sideEquiv g)
  have h : loopMarking g =
      ((Canon.StandardSurface.presentation g).comp
        (PresentedGroup.mk {Canon.SurfaceWord.orientableWord g})).comp σ.symm.toMonoidHom := by
    refine FreeGroup.ext_hom _ _ fun u => ?_
    simp only [loopMarking, FreeGroup.lift_apply_of, MonoidHom.comp_apply, σ,
      FreeGroup.freeGroupCongr_symm, MulEquiv.coe_toMonoidHom, FreeGroup.freeGroupCongr_apply,
      FreeGroup.map.of]
    show _ = representationOfTuple _ Canon.StandardSurface.relation_loops (PresentedGroup.of _)
    exact (PresentedGroup.toGroup.of _).symm
  have hb := Canon.StandardSurface.bijective_presentation g
  refine ⟨?_, ?_⟩
  · rw [h]
    exact (hb.2.comp (PresentedGroup.mk_surjective _)).comp σ.symm.surjective
  · rw [h, ← MonoidHom.comap_ker, ← MonoidHom.comap_ker, (MonoidHom.ker_eq_bot_iff _).2 hb.1,
      MonoidHom.comap_bot, show (PresentedGroup.mk {Canon.SurfaceWord.orientableWord g}).ker =
        Subgroup.normalClosure {Canon.SurfaceWord.orientableWord g} from QuotientGroup.ker_mk' _,
      comap_normalClosure_singleton]
    congr 2
    exact map_orientableWord g

/-- An automorphism with the rules of a chain on the tuple of the word descends to the one with
these rules on the loops. -/
theorem loopMarking_isChainAction (hg : 2 ≤ g) {A : ℕ → Aut g}
    (hA : Surface.Wajnryb.IsChainAction g (wordTuple g) A) {a : ℕ → MulAut (LoopGroup g)}
    (ha : Surface.Wajnryb.IsChainAction g (loops g) a) {n : ℕ} (hn : n ≤ 2 * g)
    (z : FreeGroup (Fin g ⊕ Fin g)) : loopMarking g (A n z) = a n (loopMarking g z) := by
  have hx : ∀ l < g, loopMarking g ((wordTuple g).x l) = (loops g).x l := fun l hl =>
    (loopMarking_wordTuple hl).1
  have hs : ∀ l ≤ g, loopMarking g ((wordTuple g).s l) = (loops g).s l := fun l hl => by
    rcases hl.lt_or_eq with hl | rfl
    · exact (loopMarking_wordTuple hl).2
    · rw [wordTuple_s_top, map_one, ha.s_top]
  suffices key : ∀ l < g, loopMarking g (A n ((wordTuple g).x l)) = a n ((loops g).x l) ∧
      loopMarking g (A n ((wordTuple g).s l)) = a n ((loops g).s l) by
    refine DFunLike.congr_fun (f := (loopMarking g).comp (A n).toMonoidHom)
      (g := (a n).toMonoidHom.comp (loopMarking g))
      (hom_ext_wordTuple (fun l hl => ?_) fun l hl => ?_) z <;>
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hx l hl, hs l hl.le, key l hl]
  intro l hl
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · rw [hA.zero_x l hl, ha.zero_x l hl, hA.zero_s l hl, ha.zero_s l hl]
    split_ifs <;> simp only [map_mul, map_inv, hx l hl, hs l hl.le, hx 0 (by omega),
      hx 1 (by omega), and_self]
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k + 1 ∨ n = 2 * k + 2 := ⟨(n - 1) / 2, by omega⟩
  · rw [hA.odd_x k (by omega) l hl, ha.odd_x k (by omega) l hl, hA.odd_s k (by omega) l hl,
      ha.odd_s k (by omega) l hl]
    split_ifs <;> simp only [map_mul, hx l hl, hs l hl.le, and_self]
  · rw [hA.even_x k (by omega) l hl, ha.even_x k (by omega) l hl, hA.even_s k (by omega) l hl,
      ha.even_s k (by omega) l hl]
    split_ifs <;> simp only [map_mul, map_inv, hx l hl, hs l hl.le, hs k (by omega),
      hs (k + 1) (by omega), and_self]

/-- **Generation.** A group of automorphisms fixing the surface word that contains those inner
modulo the word and lifts of the twists of the chain is everything. -/
theorem eq_top_of_isChainAction (hg : 2 ≤ g) (K : Subgroup (wordStabilizer g))
    (hinner : ∀ α : wordStabilizer g, (∃ w, ∀ z, (w * z * w⁻¹)⁻¹ * (α : Aut g) z ∈
      Subgroup.normalClosure {Surface.surfaceRelator g}) → α ∈ K)
    {A : ℕ → wordStabilizer g}
    (hA : Surface.Wajnryb.IsChainAction g (wordTuple g) fun n => (A n : Aut g))
    (hK : ∀ n ≤ 2 * g, A n ∈ K) : K = ⊤ := by
  classical
  refine eq_top_iff.2 fun θ _ => ?_
  obtain ⟨hsurj, hker⟩ := loopMarking_surjective_ker (g := g)
  obtain ⟨D⟩ := Canon.StandardSurface.exists_twistPairs hg
  let Q : Subgroup (pairGroup g) :=
    { carrier := {q | ∃ L ∈ K, ∀ z, loopMarking g ((L : Aut g) z) =
        pairAut g q (loopMarking g z)}
      one_mem' := ⟨1, one_mem _, fun z => by simp⟩
      mul_mem' := fun {q q'} ⟨L, hL, h⟩ ⟨L', hL', h'⟩ => ⟨L * L', mul_mem hL hL', fun z => by
        simp [h, h']⟩
      inv_mem' := fun {q} ⟨L, hL, h⟩ => ⟨L⁻¹, inv_mem hL, fun z => (pairAut g q).injective (by
        rw [map_inv, MulAut.apply_inv_self, InvMemClass.coe_inv, ← h, MulAut.apply_inv_self])⟩ }
  have hQ : Q.map (pairClass g) = ⊤ := by
    refine top_le_iff.1 ((Canon.StandardSurface.closure_twists_stdCurve_eq_top hg
      (T := fun i => D.twist i) fun i => D.isLeftDehnTwist i (by omega)).ge.trans
        ((Subgroup.closure_le _).2 ?_))
    rintro _ ⟨i, rfl⟩
    exact ⟨D.pair i, ⟨A i, hK i (by omega), loopMarking_isChainAction hg hA D.isChainAction
      (by omega)⟩, rfl⟩
  obtain ⟨f, p, hp⟩ := MoritaCore.exists_induces (closedOriented g) (by omega) hsurj hker θ
  let φ : MulAut (LoopGroup g) :=
    (MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective
      (f : Canon.HandlebodyProfile.Surface g ≃ₜ Canon.HandlebodyProfile.Surface g) _)).trans
      (fundamentalGroupMulEquivOfPath p)
  obtain ⟨Γ, Ψ, hΨ, -, hΨker⟩ := (closedOriented g).exists_markingHom (by omega)
    (MonoidHom.id (LoopGroup g)) bijective_id
  obtain ⟨hφ, hφΨ⟩ := hΨ f φ ⟨p, fun z => rfl⟩
  obtain ⟨q, hqQ, hqf⟩ : QuotientGroup.mk f ∈ Q.map (pairClass g) := hQ ▸ trivial
  obtain ⟨hq, hqΨ⟩ := hΨ q.1.1 _ q.2
  obtain ⟨c, hc⟩ := (hΨker (⟨φ, hφ⟩ * ⟨_, hq⟩⁻¹)).1 (by
    rw [map_mul, map_inv, hφΨ, hqΨ, mul_inv_eq_one]
    exact hqf.symm)
  obtain ⟨w, rfl⟩ := hsurj c
  obtain ⟨L, hL, hLq⟩ := hqQ
  rw [← inv_mul_cancel_right θ L]
  refine mul_mem (hinner _ ⟨w, fun z => ?_⟩) hL
  rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, map_mul, map_mul, map_inv]
  have h1 : ∀ u, φ (loopMarking g u) =
      loopMarking g w * pairAut g q (loopMarking g u) * (loopMarking g w)⁻¹ := fun u => by
    have e : φ = MulAut.conj (loopMarking g w) * pairAut g q := by
      have := congrArg (fun ψ : MulAut (LoopGroup g) => ψ * pairAut g q) hc
      simp only [Subgroup.coe_mul, InvMemClass.coe_inv] at this
      exact (inv_mul_cancel_right φ _).symm.trans this.symm
    simp [e]
  obtain ⟨u, rfl⟩ := (L : Aut g).surjective z
  rw [hLq, ← h1]
  simp only [Subgroup.coe_mul, InvMemClass.coe_inv, MulAut.mul_apply, MulAut.inv_apply_self]
  exact (hp u).symm

variable {n : ℕ}

/-- The tail carries the twist of a join to that of the next. -/
theorem tail_gamma (k : Fin n) : tail (n + 1) (gamma k) = gamma k.succ := by
  refine ext_gen (fun j => ?_) fun j => ?_ <;> induction j using Fin.cases
  all_goals simp only [genA, genB, coe_tail, tailAut_of, tailImages, gamma_gen, joinImages,
    Sum.elim_inl, Sum.elim_inr, Fin.cases_zero, Fin.cases_succ, if_true, Fin.castSucc_succ,
    Fin.succ_inj]
  all_goals split_ifs
  all_goals first
    | (simp [joinWord, behind, genA, genB, Fin.castSucc_succ]; done)
    | simp_all [Fin.ext_iff]

end FurtherProofs.DInvariant.FiniteTypeFoundations.JohnsonKernel
