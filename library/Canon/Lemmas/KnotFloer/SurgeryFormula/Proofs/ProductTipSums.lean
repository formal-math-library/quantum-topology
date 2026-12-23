/-
The tuple at the first crossing of the finger with the meridian is a cycle of the twisted sums.
-/
import Canon.FloerAnalysis.HatSquaresToZero.Proofs
import Canon.Lemmas.FloerAnalysis.Flavours.DiscCounts
import Canon.Lemmas.FloerAnalysis.GLUA.EndsReduction
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.ProductTipRegion

/-!
# The cycle at the tip

Between two tuples with one point at the meridian a class is, up to a periodic class at the
meridian of index zero, flat out of the tunnels, so its index is the number of lower crossings at
the end plus twice the multiplicity at the basepoint, and its two labels agree when those of the
periodic classes do.  The tip carries a class of index one from the tuple at the first crossing to
that at the second.  So a disc of index one from the first misses the basepoint and has the label
zero, and these are counted by the hat differential, which vanishes.

## Main results

* `KnotFloer.SurgeryFormula.IsMovePair.exists_index_of_common`: the index between such tuples.
* `KnotFloer.SurgeryFormula.IsFingerPush.exists_index`: the index from the first crossing.
* `KnotFloer.SurgeryFormula.IsFingerPush.holdsForGenericPath_discSum_eq_zero`: the cycle.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Weighted HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis.Isotopy (topPoint)
open FloerAnalysis.Degeneration (Gen Disc exponent exponent_apply existsUnique_mult)

noncomputable section

namespace FloerAnalysis.MinusTriangle

/-- The counts of discs of multiplicity zero are the entries of the hat differential. -/
private theorem levelCount_zero {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d k : ℕ} [Subsingleton (Fin k)] {a b : Fin d → Set S}
    [Finite ↥(torus a ∩ torus b)] (w : Fin k → S) (i₀ : Fin k)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (x y : ↥(torus a ∩ torus b)) :
    hatFloerDifferential SymmetricProductSpace.mk a b w w J (Finsupp.single x 1) y =
      levelCount SymmetricProductSpace.mk a b (w i₀) J x.1 y.1 0 := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk a ∩
      torus.model SymmetricProductSpace.mk b) := ‹_›
  rw [levelCount, if_neg (lt_irrefl 0)]
  exact (HatDifferential.single_apply x y).trans (HatDifferential.diskCount_congr fun _ _ =>
    and_congr_right fun _ => ⟨fun h => h i₀, fun h i => Subsingleton.elim i₀ i ▸ h⟩)

end FloerAnalysis.MinusTriangle

namespace KnotFloer.SurgeryFormula

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} {F : WindingFrame S (t + 1)}

/-- **The index between tuples with one point at the meridian**: the lower crossings at the end
plus twice the multiplicity at the basepoint; and the labels agree. -/
theorem IsMovePair.exists_index_of_common {v v' : ℝ × ℝ} {γ γ' : Circle → S}
    (h : IsMovePair F v v' γ γ') (hX : IsPreconnected (circleSet (waveFamily F 0 γ'))ᶜ)
    {w : Fin 3 → S}
    (hw : ∀ i, w i ∈ tunnelOutside F (waveFamily F v γ) (waveFamily F v' γ')) {T : Set S}
    {x y : Gen (waveFamily F v γ) (waveFamily F v' γ')}
    (hxtop : ∀ k, k ≠ F.μ → topPoint F.band v v' k ∈ SymmetricProductSpace.points x.1)
    {p : S} (hpγ : p ∈ range γ) (hpx : p ∈ SymmetricProductSpace.points x.1)
    (hpy : p ∈ SymmetricProductSpace.points y.1)
    (hP : HasMeridianClasses F (waveFamily F v γ) (waveFamily F v' γ') (w 0) T y)
    (hlabel : ∀ (χ : WhitneyClass (torus (range ∘ waveFamily F v γ))
        (torus (range ∘ waveFamily F v' γ')) y.1 y.1) (g : S → ℤ),
      IsDomain (range ∘ waveFamily F v γ) (range ∘ waveFamily F v' γ') χ g → g (w 1) = g (w 2))
    {φ : WhitneyClass (torus (range ∘ waveFamily F v γ)) (torus (range ∘ waveFamily F v' γ'))
      x.1 y.1} {μ : ℤ} {f : S → ℤ}
    (hμ : IsMaslovIndex (range ∘ waveFamily F v γ) (range ∘ waveFamily F v' γ') φ μ)
    (hf : IsDomain (range ∘ waveFamily F v γ) (range ∘ waveFamily F v' γ') φ f) :
    ∃ D : ℕ, μ = D + 2 * f (w 0) ∧ f (w 1) = f (w 2) := by
  have hB := h.isCurveFamily
  have hC := h.isCurveFamily'
  obtain ⟨s, s', -, -, hs, hs', -, -, hj, -⟩ := exists_boundary_jumps hB hC hf
  -- the point at the meridian is the same, so the jump there is one number
  have key : ∀ {u : Fin (t + 1) → ℝ} {z : SymmetricProductSpace S (t + 1)},
      SymmetricProductSpace.mk (fun k => waveFamily F v γ k (Circle.exp (u k))) = z →
      p ∈ SymmetricProductSpace.points z → waveFamily F v γ F.μ (Circle.exp (u F.μ)) = p := by
    intro u z hz hp
    subst hz
    obtain ⟨j, hj⟩ := SymmetricProductSpace.mem_points_mk.1 hp
    by_contra hne
    refine disjoint_left.1 (hB.disjoint (i := j) (j := F.μ) fun e => hne (e ▸ hj)) ⟨_, hj⟩ ?_
    show p ∈ range (waveFamily F v γ F.μ)
    rwa [waveFamily_self]
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
    (hB.injective F.μ ((key hs' hpy).trans (key hs hpx).symm))
  obtain ⟨χ₀, g, hg, hμg, hgj, -⟩ := hP (-m)
  have hd := isDomain_juxtapose x.2 y.2 y.2 hf hg
  have hμd := (isMaslovIndex_juxtapose hB hC h.crosses_families x.2 y.2 y.2 hμ hμg
    (μ + 2 * g (w 0))).2 rfl
  have hflat : ∀ θ, (∀ j, waveFamily F v γ F.μ (Circle.exp θ) ∉ range (waveFamily F v' γ' j)) →
      HasJump (f + g) (waveFamily F v γ F.μ) θ 0 := fun θ hθ => by
    have e := (hj F.μ θ hθ).add (hgj θ hθ)
    rwa [hm, DomainDetermines.crossCount_add_int_mul, add_neg_cancel] at e
  have hval : ∀ q ∈ tunnelOutside F (waveFamily F v γ) (waveFamily F v' γ'),
      (f + g) q = f (w 0) + g (w 0) := fun q hq =>
    h.eq_on_tunnelOutside hX hd hflat hq (hw 0)
  obtain ⟨Dg, hDg0, hDg⟩ := h.exists_degree (p₀ := w 0) fun e => (hw 0).1 e
  have hD := hDg x ((hDg0 x).2 hxtop) y _ _ _ _ hμd hd hval
  have h12 : (f + g) (w 1) = (f + g) (w 2) := (hval _ (hw 1)).trans (hval _ (hw 2)).symm
  simp only [Pi.add_apply, hlabel χ₀ g hg] at h12
  exact ⟨Dg y, by linarith, add_right_cancel h12⟩

/-- A sum over discs all of multiplicity zero and weight one vanishes where their count does. -/
theorem discSum_eq_zero_of_forall {d l : ℕ} {α β : Fin d → Circle → S} {z : S} {w : Fin l → S}
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {Λ : Type*} [CommRing Λ] [Algebra (ZMod 2) Λ] {u : Fin l → Λ} {x y : Gen α β}
    (hα : IsCurveFamily α) (hβ : IsCurveFamily β) (hαβ : Crosses α β)
    (hz : z ∈ offCurves (range ∘ α) (range ∘ β))
    (hall : ∀ t : Disc α β J x y, IsClassMultiplicity (range ∘ α) (range ∘ β) z t.1.1 0 ∧
      discWeight u α β w J t = 1)
    (hfin : Finite (DiscLevels.LevelDisc α β z J x y 0))
    (hhat : DiscLevels.count α β z J x y 0 = 0) : discSum u α β w J x y = 0 := by
  classical
  let ee : Disc α β J x y ≃ DiscLevels.LevelDisc α β z J x y 0 :=
    (Equiv.subtypeUnivEquiv fun t => (hall t).1).symm
  have : Finite (Disc α β J x y) := Finite.of_equiv _ ee.symm
  let instDiscFintype := Fintype.ofFinite (Disc α β J x y)
  have hcard : (Nat.card (Disc α β J x y) : ZMod 2) = 0 := by
    rw [Nat.card_congr ee, ← DiscLevels.levelCount_eq_natCard hα hβ hαβ hz le_rfl hfin]
    exact hhat
  rw [discSum, finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun t _ => (hall t).2,
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_one]
  rw [← map_natCast (algebraMap (ZMod 2) Λ), hcard, map_zero]

/-- The discs of multiplicity zero at the basepoint between two generators are finitely many
where those that avoid it are. -/
theorem finite_levelDisc_zero {D : PointedDiagram} [Subsingleton (Fin D.k)] (i₀ : Fin D.k)
    {J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p} {x y : D.Generator}
    (hfin : {p : Σ y : D.Generator, WhitneyClass (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 |
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w p.2 ∧
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) p.2 1 ∧
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 p.1.1 p.2).Nonempty}.Finite)
    (horb : ∀ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ).Finite) :
    Finite (DiscLevels.LevelDisc D.lower D.upper (D.w i₀) J x y 0) := by
  let Cl := {χ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 //
    IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w χ ∧
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 1 ∧
    (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 χ).Nonempty}
  have : Finite Cl := (hfin.preimage (sigma_mk_injective (i := y)).injOn).to_subtype
  have : ∀ q : Cl, Finite ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 q.1) := fun q => (horb q.1 q.2.1 q.2.2.1).to_subtype
  refine Finite.of_injective (β := Σ q : Cl, ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 q.1))
    (fun d => ⟨⟨d.1.1.1, fun i n => Subsingleton.elim i₀ i ▸
      ⟨fun h => (existsUnique_mult d.1.1.1 (D.w_notMem i₀)).unique h d.2, fun h => h ▸ d.2⟩,
      d.1.1.2, ⟨_, d.1.2.2⟩⟩, d.1.2⟩) ?_
  rintro ⟨⟨⟨χ₁, hχ₁⟩, u₁⟩, hk₁⟩ ⟨⟨⟨χ₂, hχ₂⟩, u₂⟩, hk₂⟩ he
  obtain ⟨hq, hu⟩ := Sigma.mk.inj he
  obtain rfl : χ₁ = χ₂ := congrArg Subtype.val hq
  obtain rfl := eq_of_heq hu
  rfl

namespace IsFingerPush

variable {a₀ δ₀ κ ν : ℝ} {q : ℕ} {i : ℤ} {δ : Circle → S} {Z : Set S}
  {G : ℝ × ℝ → S} {e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S}
  (P : IsFingerPush F a₀ δ₀ q i κ ν δ Z G e) (hq : 0 < q) (hδ : 0 < δ₀) (hδ1 : δ₀ ≤ 1)
  (hν : 0 < ν) (hν' : ν < 1 / 8) {v : ℝ × ℝ} (hv : |v.1| + |v.2| ≤ 1 / 4) (hv0 : v ≠ 0)
  (hb : ∀ s, |lowHeight κ ν F.s₀ s| < 3 / 4) (hneg : ∀ s, lowHeight κ ν F.s₀ s ≠ 0)
  {u₁ : ℝ} (hu₁ : u₁ ∈ Ioo (1 / 4 : ℝ) (1 / 2))
  (hgu : fingerEdge a₀ δ₀ q i ν u₁ = windowParam a₀ δ₀ q (i + 1) 0)
  {w : Fin 3 → S}
  (hw : ∀ j, w j ∈ tunnelOutside F
    (waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
    (waveFamily F 0 (F.core F.μ)))
  (hwZ : ∀ j, w j ∈ Z ∨ ∃ p : ℝ × ℝ, w j = G p ∧ |p.2| < 1 ∧
    p.1 ∈ fingerSpan a₀ δ₀ q i ν ∧ p.1 ≤ windowParam a₀ δ₀ q (i + 1) 0) {T : Set S}
  (hP : ∀ y, HasMeridianClasses F
    (waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
    (waveFamily F 0 (F.core F.μ)) (w 0) T y)
  (hlabel : ∀ (y : Gen (waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
      (waveFamily F 0 (F.core F.μ)))
    (χ : WhitneyClass
      (torus (range ∘ waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀))))
      (torus (range ∘ waveFamily F 0 (F.core F.μ))) y.1 y.1) (g : S → ℤ),
    IsDomain (range ∘ waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
      (range ∘ waveFamily F 0 (F.core F.μ)) χ g → g (w 1) = g (w 2))
  {θ : Gen (waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
    (waveFamily F 0 (F.core F.μ))}
  (hθ : θ.1 = moveTuple F v 0 (G (windowParam a₀ δ₀ q (i + 1) 0, u₁)))

include P hq hδ hδ1 hν hν' hv hv0 hb hneg hu₁ hgu hw hwZ hP hlabel hθ

/-- **The index from the first crossing**: at least twice the multiplicity at the basepoint; and
the labels agree. -/
theorem exists_index {y : Gen (waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
      (waveFamily F 0 (F.core F.μ))}
    {φ : WhitneyClass
      (torus (range ∘ waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀))))
      (torus (range ∘ waveFamily F 0 (F.core F.μ))) θ.1 y.1} {μ : ℤ} {f : S → ℤ}
    (hμ : IsMaslovIndex
      (range ∘ waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
      (range ∘ waveFamily F 0 (F.core F.μ)) φ μ)
    (hf : IsDomain (range ∘ waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
      (range ∘ waveFamily F 0 (F.core F.μ)) φ f) :
    ∃ c : ℕ, μ = c + 2 * f (w 0) ∧ f (w 1) = f (w 2) := by
  have hb1 : ∀ s, |lowHeight κ ν F.s₀ s| < 1 := fun s => (hb s).trans (by norm_num)
  have h := P.isMovePair_pushed hq hδ hδ1 hν hν' hv hv0 hb hneg
  have hX : IsPreconnected (circleSet (waveFamily F 0 (F.core F.μ)))ᶜ := by
    rw [waveFamily_core]; exact F.core_isPreconnected
  have htops : ∀ {z : SymmetricProductSpace S (t + 1)} {p : S}, z = moveTuple F v 0 p →
      p ∈ SymmetricProductSpace.points z ∧
      ∀ k, k ≠ F.μ → topPoint F.band v 0 k ∈ SymmetricProductSpace.points z := by
    rintro z p rfl
    rw [points_moveTuple]
    exact ⟨Multiset.mem_cons_self _ _, fun k hk => Multiset.mem_cons_of_mem
      (Multiset.mem_map.2 ⟨k, Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩, rfl⟩)⟩
  -- the point of the end at the meridian is one of the two crossings
  obtain ⟨fy, hfy, hy⟩ := y.2.1
  obtain ⟨fy', hfy', hy'⟩ := y.2.2
  have hpy : fy F.μ ∈ SymmetricProductSpace.points y.1 :=
    hy ▸ SymmetricProductSpace.mem_points_mk.2 ⟨F.μ, rfl⟩
  have hpB : fy F.μ ∈ range (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)) := by
    have := hfy F.μ
    rwa [comp_apply, waveFamily_self] at this
  have hpC : fy F.μ ∈ range (F.core F.μ) := by
    rw [← hy'] at hpy
    obtain ⟨j, hj⟩ := SymmetricProductSpace.mem_points_mk.1 hpy
    rcases eq_or_ne j F.μ with rfl | hne
    · have := hfy' F.μ
      rwa [comp_apply, waveFamily_self, hj] at this
    · exact absurd (hj ▸ hfy' j) (disjoint_left.1
        ((P.pushed_core_pairs hq hδ hδ1 hν hν' hv hv0 hb hneg).1 F.μ j hne.symm) (hfy F.μ))
  obtain ⟨u, hu, heu, hpu⟩ := P.mem_core_pushed hq hδ hδ1 hν hν' hneg hb1 hpC hpB
  obtain ⟨-, -, -, v₁, hv₁, -, -, -, -, -, honce⟩ :=
    fingerEdge_spec (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  obtain rfl : u₁ = v₁ := (honce u₁ (abs_lt.2 ⟨by linarith [hu₁.1], by linarith [hu₁.2]⟩) hgu).elim
    id fun he => absurd he (by linarith [hu₁.2, hv₁.2])
  rcases honce u hu heu with rfl | rfl
  · obtain ⟨hpx, hxtop⟩ := htops hθ
    rw [← hpu] at hpx
    exact h.exists_index_of_common hX hw hxtop hpB hpx hpy (hP y)
      (hlabel y) hμ hf
  · obtain ⟨θ', ψ, fψ, hθ', hψ, hμψ, hψZ⟩ :=
      P.exists_tipClass hq hδ hδ1 hν hν' hv hv0 hb hneg hu₁ hgu hθ fun hm => (hw 0).1 hm
    obtain ⟨hpx, hxtop⟩ := htops hθ'
    rw [← hpu] at hpx
    obtain ⟨ψ', -, -, hψ', hμψ'⟩ := exists_inverse_class h.isCurveFamily h.isCurveFamily'
      h.crosses_families θ.2 θ'.2 ψ
    obtain ⟨c, hc, h12⟩ := h.exists_index_of_common hX hw hxtop hpB hpx
      hpy (hP y) (hlabel y)
      ((isMaslovIndex_juxtapose h.isCurveFamily h.isCurveFamily' h.crosses_families θ'.2 θ.2 y.2
        (hμψ' 1 hμψ) hμ (-1 + μ)).2 rfl)
      (isDomain_juxtapose θ'.2 θ.2 y.2 (hψ' fψ hψ) hf)
    simp only [Pi.add_apply, Pi.neg_apply, hψZ _ (hwZ _), neg_zero, zero_add] at hc h12
    exact ⟨c + 1, by push_cast; linarith, h12⟩

/-- **The twisted sums from the first crossing vanish** where the hat differential does. -/
theorem discSum_eq_zero {J : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
    {y : Gen (waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
      (waveFamily F 0 (F.core F.μ))}
    (hnn : ∀ (d : Disc (waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
        (waveFamily F 0 (F.core F.μ)) J θ y) k,
      IsClassMultiplicity
        (range ∘ waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
        (range ∘ waveFamily F 0 (F.core F.μ)) (w 0) d.1.1 k → 0 ≤ k)
    (hfin : Finite (DiscLevels.LevelDisc
      (waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
      (waveFamily F 0 (F.core F.μ)) (w 0) J θ y 0))
    (hhat : DiscLevels.count (waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
      (waveFamily F 0 (F.core F.μ)) (w 0) J θ y 0 = 0) (N m : ℕ) :
    discSum (twistedValue N m)
      (waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
      (waveFamily F 0 (F.core F.μ)) w J θ y = 0 := by
  have h := P.isMovePair_pushed hq hδ hδ1 hν hν' hv hv0 hb hneg
  refine discSum_eq_zero_of_forall h.isCurveFamily h.isCurveFamily' h.crosses_families (hw 0).1
    (fun d => ?_) hfin hhat
  obtain ⟨f, hf⟩ := exists_isDomain d.1.1
  obtain ⟨c, hc, h12⟩ :=
    P.exists_index hq hδ hδ1 hν hν' hv hv0 hb hneg hu₁ hgu hw hwZ hP hlabel hθ d.1.2 hf
  have hn := hnn d _ ((hf _ (hw 0).1 _).2 rfl)
  have h0 : f (w 0) = 0 := by omega
  refine ⟨(hf _ (hw 0).1 _).2 h0.symm, ?_⟩
  have he := fun j => exponent_apply (fun k => (hw k).1) ((hf _ (hw j).1 _).2 rfl)
  rw [discWeight, weight_twistedValue, he 0, he 1, he 2, h12, h0]
  simp [AddMonoidAlgebra.one_def]

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y}
  {K : Knot.Link (𝓡 3) Y 1} {Tu : Knot.Tube K} {φ : Fin t → E3 → Y} {X : Type} [TopologicalSpace X]
  [T2Space X] [CompactSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y} {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X}
  {σ : ℝ × ℝ → ℝ}

/-- **The tuple at the first crossing is a cycle** of the twisted sums for generic paths. -/
theorem holdsForGenericPath_discSum_eq_zero (I : BP.MoveInputs)
    (W : IsTubeFrame Tu φ (Diag.level C ∘ Φ) F a₀ δ₀ σ) (hC : SurfaceCollar oY Tu φ oX C)
    (ho : Tu.PreservesOrientation oY) (hφ : IsTunnelCharts Tu.closedTube φ)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior Tu φ))
    (hp₀ : w 0 ∉
      circleSet (waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀))) ∪
      circleSet (waveFamily F 0 (F.core F.μ)))
    (hD : ((P.isMovePair_pushed hq hδ hδ1 hν hν' hv hv0 hb hneg).diagram hp₀).IsAdmissible)
    (A : AnalyticData ((P.isMovePair_pushed hq hδ hδ1 hν hν' hv hv0 hb hneg).diagram hp₀))
    (N m : ℕ) :
    A.HoldsForGenericPath fun (J : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
        TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x) =>
      ∀ y, discSum (twistedValue N m)
        (waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
        (waveFamily F 0 (F.core F.μ)) w J θ y = 0 := by
  classical
  let D := (P.isMovePair_pushed hq hδ hδ1 hν hν' hv hv0 hb hneg).diagram hp₀
  obtain ⟨G₁, hG₁, hd₁, hP₁⟩ :=
    P.holdsForGenericPath_eq_zero hq hδ hδ1 hν hν' hv hv0 hb hneg I W hC ho hφ hH hp₀ hD A
  obtain ⟨G₂, hG₂, hd₂, hP₂⟩ := hatDifferential_finite_comp_self_eq_zero_and_filtered_proved D hD A
  have := A.baireSpace_nearlySymmetricPaths
  refine ⟨G₁ ∩ G₂, hG₁.inter hG₂, Dense.inter_of_Gδ hG₁ hG₂ hd₁ hd₂, fun J hJ y => ?_⟩
  let J₀ : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x := J.1
  let B := waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀))
  let C' := waveFamily F 0 (F.core F.μ)
  obtain ⟨hfin, hfin', -, -⟩ := hP₂ J hJ.2
  have hzero := DFunLike.congr_fun (LinearMap.congr_fun (hP₁ J hJ.1) (Finsupp.single θ 1)) y
  have : Finite ↥(torus (range ∘ B) ∩ torus (range ∘ C')) := D.finite_generator
  have : Subsingleton (Fin D.k) := inferInstanceAs (Subsingleton (Fin 1))
  refine P.discSum_eq_zero hq hδ hδ1 hν hν' hv hv0 hb hneg hu₁ hgu hw hwZ hP hlabel hθ
    (fun d k hk => ?_) ?_ ?_ N m
  · obtain ⟨V, hV, -⟩ := d.2.2
    exact GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData J.2.1 hV (hw 0).1 hk
  · exact finite_levelDisc_zero (D := D) (0 : Fin 1) (hfin θ) (hfin' θ y)
  · exact (MinusTriangle.levelCount_zero (fun _ : Fin 1 => w 0) 0 J₀ θ y).symm.trans hzero

end IsFingerPush

end KnotFloer.SurgeryFormula

end
