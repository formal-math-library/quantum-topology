import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Relations.Model
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Stabiliser.Separation.Configuration
import Canon.Surface.Wajnryb.Proofs.Stabiliser.Separation.Marking
import Canon.Surface.Wajnryb.Proofs.Stabiliser.Separation.MoverWords

/-!
# The standard configuration as a marking

Read in the surface group through its loops, the twists about the curves of the standard
configuration are the twists along the circles of their labels. So a homomorphism that sends a
family to these twists has a marking by the configuration.

## Main results

* `FurtherProofs.DInvariant.Surface.Wajnryb.exists_surfaceTwists`,
  `FurtherProofs.DInvariant.Surface.Wajnryb.exists_modelMarking`
* `FurtherProofs.DInvariant.Surface.Wajnryb.exists_twistMarking` -/

open Set Function

open scoped Manifold ContDiff

open Canon.HandlebodyProfile Canon.StandardSurface FurtherProofs.DInvariant.Canon.StandardSurface

open Canon.CharacterVariety.HandlebodyDensity

open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

noncomputable section

namespace FurtherProofs.DInvariant.Surface.Wajnryb

open _root_.Surface _root_.Surface.Wajnryb

open FurtherProofs.DInvariant

variable {g : ℕ}

/-- Two families with the rules of the chain on the universal tuple agree. -/
theorem IsChainAction.eq_of_le {a b : ℕ → MulAut (SurfaceGroup g)}
    (ha : IsChainAction g (universalTuple g) a) (hb : IsChainAction g (universalTuple g) b)
    {n : ℕ} (hn : n ≤ 2 * g) : a n = b n := by
  have hval : ∀ l < g, a n ((universalTuple g).x l) = b n ((universalTuple g).x l) ∧
      a n ((universalTuple g).s l) = b n ((universalTuple g).s l) := fun l hl => by
    rcases Nat.eq_zero_or_pos n with rfl | h0
    · exact ⟨(ha.zero_x l hl).trans (hb.zero_x l hl).symm,
        (ha.zero_s l hl).trans (hb.zero_s l hl).symm⟩
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [show 2 * (k + 1) = 2 * k + 2 by ring]
      exact ⟨(ha.even_x k (by omega) l hl).trans (hb.even_x k (by omega) l hl).symm,
        (ha.even_s k (by omega) l hl).trans (hb.even_s k (by omega) l hl).symm⟩
    · exact ⟨(ha.odd_x k (by omega) l hl).trans (hb.odd_x k (by omega) l hl).symm,
        (ha.odd_s k (by omega) l hl).trans (hb.odd_s k (by omega) l hl).symm⟩
  refine MulEquiv.ext fun z => DFunLike.congr_fun (surfaceHom_ext (f := (a n).toMonoidHom)
    (f' := (b n).toMonoidHom) (tuple_ext (fun l => ?_) fun l => ?_)) z <;>
    rcases lt_or_ge l g with hl | hl
  · exact (hval l hl).1
  · simp [Tuple.map, (isSupported_universalTuple g l hl).1]
  · exact (hval l hl).2
  · simp [Tuple.map, (isSupported_universalTuple g l hl).2]

/-- The automorphisms of the twists of the configuration. -/
theorem exists_surfaceTwists (hg : 2 ≤ g) :
    ∃ F : ℕ → homeoGroup (leftOrientation g) (∅ : Set (Canon.HandlebodyProfile.Surface g)),
      ∀ (n : ℕ) (hv : (configCircle n).Valid g), n ≤ 2 * g →
        IsLeftDehnTwist (leftOrientation g) (stdCurve g n) (QuotientGroup.mk (F n)) ∧
          (F n : Canon.HandlebodyProfile.Surface g ≃ₜ Canon.HandlebodyProfile.Surface g).Induces
            (presentation g) (Circle.surfaceAut hv 1) := by
  classical
  obtain ⟨F, a, hF, ha⟩ := exists_chainTwists hg
  refine ⟨F, fun n hv hn => ⟨(hF n hn).1, ?_⟩⟩
  set E := MulEquiv.ofBijective (presentation g) (bijective_presentation g)
  let A : ℕ → MulAut (SurfaceGroup g) := fun i => E.trans ((a i).trans E.symm)
  have hA : ∀ i z, presentation g (A i z) = a i (presentation g z) := fun i z =>
    E.apply_symm_apply _
  let B : ℕ → MulAut (SurfaceGroup g) := fun i => if h : (configCircle i).Valid g then
    Circle.surfaceAut h 1 else 1
  have hB : ∀ i (σ : Wajnryb.Circle) (hσ : σ.Valid g), configCircle i = σ →
      B i = Circle.surfaceAut hσ 1 := fun i σ hσ e => by
    subst e
    exact dif_pos hσ
  have hchainB : IsChainAction g (universalTuple g) B := by
    refine isChainAction_surfaceAut B hg (fun h => hB 0 _ h rfl)
      (fun k h => hB _ _ h (by simp [configCircle])) (fun k h => hB _ _ h ?_)
    rw [configCircle, if_neg (by omega)]
    congr 1
    omega
  have hinj := (bijective_presentation g).1
  have hx : ∀ l < g, presentation g ((universalTuple g).x l) = (loops g).x l := fun l hl =>
    (map_presentation_tuple hl).1
  have hs : ∀ l ≤ g, presentation g ((universalTuple g).s l) = (loops g).s l := fun l hl => by
    rcases hl.lt_or_eq with hl | rfl
    · exact (map_presentation_tuple hl).2
    · rw [(isSupported_universalTuple l l le_rfl).2, map_one, loops_s_eq_one le_rfl]
  have hchainA : IsChainAction g (universalTuple g) A := by
    refine ⟨(isSupported_universalTuple g g le_rfl).2, fun k hk l hl => hinj ?_,
      fun k hk l hl => hinj ?_, fun k hk l hl => hinj ?_, fun k hk l hl => hinj ?_,
      fun l hl => hinj ?_, fun l hl => hinj ?_⟩
    · rw [hA, hx l hl, ha.odd_x k hk l hl]
    · rw [hA, hs l hl.le, ha.odd_s k hk l hl]
      split_ifs <;> simp only [map_mul, hx l hl, hs l hl.le]
    · rw [hA, hx l hl, ha.even_x k hk l hl]
      split_ifs <;> simp only [map_mul, map_inv, hx l hl, hs k hk.le, hs (k + 1) hk]
    · rw [hA, hs l hl.le, ha.even_s k hk l hl]
    · rw [hA, hx l hl, ha.zero_x l hl]
      split_ifs <;> simp only [map_mul, map_inv, hx l hl, hx 0 (by omega), hx 1 (by omega)]
    · rw [hA, hs l hl.le, ha.zero_s l hl]
      split_ifs <;> simp only [map_mul, hs l hl.le, hx 0 (by omega), hx 1 (by omega)]
  rw [← hB n _ hv rfl, ← hchainA.eq_of_le hchainB hn]
  obtain ⟨p, hp⟩ := (hF n hn).2
  exact ⟨p, fun z => (hA n z).trans (hp (presentation g z))⟩

/-- The automorphisms of the surface group realised on the model and their classes. -/
theorem exists_modelMarking (hg : 1 ≤ g) :
    ∃ (Γ : Subgroup (MulAut (SurfaceGroup g)))
    (Ψ : Γ →* HomeoMod (leftOrientation g) (∅ : Set (Canon.HandlebodyProfile.Surface g))),
    (∀ (f : homeoGroup (leftOrientation g) (∅ : Set (Canon.HandlebodyProfile.Surface g)))
      (ψ : MulAut (SurfaceGroup g)),
      (f : Canon.HandlebodyProfile.Surface g ≃ₜ Canon.HandlebodyProfile.Surface g).Induces
        (presentation g) ψ → ∃ h : ψ ∈ Γ, Ψ ⟨ψ, h⟩ = QuotientGroup.mk f) ∧
    ∀ ψ : Γ, Ψ ψ = 1 ↔
      (ψ : MulAut (SurfaceGroup g)) ∈ (MulAut.conj : _ →* MulAut (SurfaceGroup g)).range := by
  obtain ⟨Γ, Ψ, h1, -, h2⟩ := (closedOriented g).exists_markingHom hg (presentation g)
    (bijective_presentation g)
  exact ⟨Γ, Ψ, h1, h2⟩

/-- **The marking of the model.** In genus three and more a homomorphism to the mapping class
group of the standard surface sending a family to the left-handed twists about the curves of the
configuration has a marking, in which an automorphism induced by a homeomorphism goes to its
class. -/
theorem exists_twistMarking (hg : 3 ≤ g) {G : Type*} [Group G] {x : ℕ → G}
    (φ : G →* HomeoMod (leftOrientation g) (∅ : Set (Canon.HandlebodyProfile.Surface g)))
    (hφ : ∀ i ≤ 2 * g, IsLeftDehnTwist (leftOrientation g) (stdCurve g i) (φ (x i))) :
    ∃ Mk : TwistMarking g x φ,
      ∀ (f : homeoGroup (leftOrientation g) (∅ : Set (Canon.HandlebodyProfile.Surface g)))
        (ψ : MulAut (SurfaceGroup g)),
        (f : Canon.HandlebodyProfile.Surface g ≃ₜ Canon.HandlebodyProfile.Surface g).Induces
          (presentation g) ψ → ∃ h : ψ ∈ Mk.Γ, Mk.Ψ ⟨ψ, h⟩ = QuotientGroup.mk f := by
  classical
  obtain ⟨Γ, Ψ, hind, hker⟩ := exists_modelMarking (g := g) (by omega)
  have : CompactSpace (Canon.HandlebodyProfile.Surface g) :=
    (closedOriented g).isOfType.compactSpace
  obtain ⟨F, hF⟩ := exists_surfaceTwists (g := g) (by omega)
  have htwist : ∀ (i : ℕ) (hv : (configCircle i).Valid g), i ≤ 2 * g →
      ∃ h : Circle.surfaceAut hv 1 ∈ Γ, Ψ ⟨_, h⟩ = φ (x i) := fun i hv hi => by
    obtain ⟨h, hΨ⟩ := hind (F i) _ (hF i hv hi).2
    exact ⟨h, hΨ.trans ((hF i hv hi).1.eq (Sg := closedOriented g) (hφ i hi))⟩
  choose hmem hval using htwist
  let a : ℕ → Γ := fun i => if hi : i ≤ 2 * g then
    ⟨_, hmem i (configCircle_valid (by omega) hi) hi⟩ else 1
  let A : ℕ → MulAut (SurfaceGroup g) := fun i => a i
  have hA : ∀ i (hi : i ≤ 2 * g) (σ : Wajnryb.Circle) (hσ : σ.Valid g), configCircle i = σ →
      A i = Circle.surfaceAut hσ 1 := fun i hi σ hσ e => by
    subst e
    simp only [A, a, dif_pos hi]
  have hchain : IsChainAction g (universalTuple g) A := by
    refine isChainAction_surfaceAut A (by omega) (fun h => hA 0 (Nat.zero_le _) _ h rfl)
      (fun k h => hA _ (by change k < g at h; omega) _ h (by simp [configCircle]))
      (fun k h => hA _ (by change k < g at h; omega) _ h ?_)
    rw [configCircle, if_neg (by omega)]
    congr 1
    omega
  have hw : ∀ i ≤ 2 * g, Ψ (a i) = φ (x i) := fun i hi => by
    simp only [a, dif_pos hi]
    exact hval i _ hi
  refine ⟨⟨Γ, Ψ, hker, fun i hv hi => ⟨hmem i hv hi, hval i hv hi⟩, fun hv => ?_, fun hv => ?_⟩,
    hind⟩
  · have e : (Γ.subtype (lanternWord a 0) : MulAut (SurfaceGroup g)) = Circle.surfaceAut hv 1 :=
      (map_lanternWord Γ.subtype 0).trans (lanternWord_zero_eq_surfaceAut hchain hg hv)
    refine ⟨e ▸ (lanternWord a 0).2, ?_⟩
    rw [show (⟨Circle.surfaceAut hv 1, e ▸ (lanternWord a 0).2⟩ : Γ) = lanternWord a 0 from
      Subtype.ext e.symm, map_lanternWord, map_lanternWord]
    simp [lanternWord, shiftMover, skipMover, hw 0 (by omega), hw 1 (by omega), hw 2 (by omega),
      hw 3 (by omega), hw 4 (by omega), hw 5 (by omega)]
  · have e : (Γ.subtype (otherWord a) : MulAut (SurfaceGroup g)) = Circle.surfaceAut hv 1 :=
      (map_otherWord Γ.subtype).trans (otherWord_eq_surfaceAut hchain hg hv)
    refine ⟨e ▸ (otherWord a).2, ?_⟩
    rw [show (⟨Circle.surfaceAut hv 1, e ▸ (otherWord a).2⟩ : Γ) = otherWord a from
      Subtype.ext e.symm, map_otherWord, map_otherWord]
    simp [otherWord, otherMover, hw 0 (by omega), hw 1 (by omega), hw 2 (by omega),
      hw 3 (by omega), hw 4 (by omega)]

end FurtherProofs.DInvariant.Surface.Wajnryb

end
