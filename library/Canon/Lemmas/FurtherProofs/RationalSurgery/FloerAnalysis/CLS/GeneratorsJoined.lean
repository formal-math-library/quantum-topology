/-
Two points of both tori are joined by a class when the circles span the loops of the surface.
-/
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromDomainOne
import Canon.Lemmas.FundamentalGroup.CircleDisplacement
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.CLS.ClassExistence

/-!
# Points of both tori are joined by classes

Let every loop of a closed surface pair with the maps to the circle as an integral combination of
the curves of two families.  Take arcs in the two tori between two common points.  The turns of
a circle map along these arcs are the turns along loops at one base point, so they are such a
combination, and moving the ends of the arcs by whole turns makes them zero for every map.  The
arcs then bound a Whitney disk, when the tuples have at least two entries or the genus is at most
one.

## Main results

* `FloerAnalysis.Joined.exists_circle_degree`: a loop as a map of the circle.
* `FloerAnalysis.Joined.exists_angles`: arcs invisible to all maps to the circle.
* `FloerAnalysis.exists_whitneyClass_of_angles`, `FloerAnalysis.exists_whitneyClass_of_span`:
  the class.
-/

open Set Metric Topology HeegaardFloer HeegaardFloer.CurveFamily
open scoped unitInterval Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis

namespace Joined

variable {S : Type*} [TopologicalSpace S]

/-- Paths along which a map to the circle makes equally many turns have homotopic images. -/
theorem homotopic_map_of_displacement_eq (ℓ : C(S, Circle)) {x y : S} (γ γ' : Path x y)
    (h : Circle.displacement ℓ γ = Circle.displacement ℓ γ') :
    (γ.map ℓ.continuous).Homotopic (γ'.map ℓ.continuous) := by
  obtain ⟨L, hL⟩ := Circle.exists_angle ℓ γ
  obtain ⟨L', hL'⟩ := Circle.exists_angle ℓ γ'
  rw [Circle.displacement_eq ℓ γ L hL, Circle.displacement_eq ℓ γ' L' hL',
    div_left_inj' (by positivity)] at h
  let p : Path (L 0) (L 1) := ⟨L, rfl, rfl⟩
  let p' : Path (L 0) (L 1) :=
    ⟨⟨fun s => L' s + (L 0 - L' 0), by fun_prop⟩, by simp, by simp only; linarith⟩
  have he : ∀ s, Circle.exp (p' s) = ℓ (γ' s) := fun s => by
    change Circle.exp (L' s + (L 0 - L' 0)) = _
    simp [Circle.exp_add, Circle.exp_sub, hL, hL']
  have h0 : ℓ x = Circle.exp (L 0) := by rw [hL, γ.source]
  have h1 : ℓ y = Circle.exp (L 1) := by rw [hL, γ.target]
  obtain ⟨H⟩ := (SimplyConnectedSpace.paths_homotopic p p').map ⟨_, Circle.exp.continuous⟩
  refine ⟨(H.pathCast h0 h1).cast ?_ ?_⟩ <;> refine Path.ext (funext fun s => ?_)
  · exact hL s
  · exact he s

/-- A loop as a map of the circle: its turns are degrees. -/
theorem exists_circle_degree {o : S} (γ : Path o o) :
    ∃ c : C(Circle, S), ∀ u : C(S, Circle),
      Circle.displacement u γ = Circle.degree (u.comp c) := by
  have hG : Continuous fun θ : ℝ => γ.extend (Int.fract (θ / (2 * π))) :=
    ContinuousOn.comp_fract (f := fun _ : ℝ => γ.extend)
      (γ.continuous_extend.comp continuous_snd).continuousOn (by fun_prop) fun _ => by simp
  have hfac : Function.FactorsThrough (fun θ : ℝ => γ.extend (Int.fract (θ / (2 * π))))
      Circle.exp := fun θ θ' h => by
    obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 h
    refine congrArg γ.extend ?_
    rw [show (θ' + m * (2 * π)) / (2 * π) = θ' / (2 * π) + m by
      field_simp, Int.fract_add_intCast]
  refine ⟨isQuotientMap_exp.lift ⟨_, hG⟩ hfac, fun u => ?_⟩
  set c := isQuotientMap_exp.lift ⟨_, hG⟩ hfac
  obtain ⟨H, hH⟩ := Circle.exists_lift (u.comp c)
  have hc : ∀ r : I, c (Circle.exp (2 * π * r)) = γ r := fun r => by
    have hlift : ∀ θ : ℝ, c (Circle.exp θ) = γ.extend (Int.fract (θ / (2 * π))) := fun θ =>
      congrFun (congrArg DFunLike.coe (isQuotientMap_exp.lift_comp ⟨_, hG⟩ hfac)) θ
    rw [hlift, show 2 * π * (r : ℝ) / (2 * π) = r by field_simp]
    rcases r.2.2.lt_or_eq with h | h
    · rw [Int.fract_eq_self.2 ⟨r.2.1, h⟩, Path.extend_extends']
    · obtain rfl : r = 1 := Subtype.ext h
      simp
  rw [Circle.displacement_eq u γ ⟨fun r => H (2 * π * r), by fun_prop⟩ fun r => by
    change Circle.exp (H _) = _
    rw [hH, ContinuousMap.comp_apply, hc]]
  have h2 := Circle.lift_add_two_pi H.continuous hH 0
  rw [zero_add] at h2
  simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero, mul_one, mul_zero, h2]
  field_simp
  ring

/-- Whole turns at the end of an arc of a closed curve add the degree of the map along it. -/
theorem displacement_curvePath_add (u : C(S, Circle)) (c : C(Circle, S)) (s t : ℝ) (n : ℤ) :
    Circle.displacement u (curvePath c c.continuous s (t + n * (2 * π))) =
      Circle.displacement u (curvePath c c.continuous s t) + n * Circle.degree (u.comp c) := by
  obtain ⟨H, hH⟩ := Circle.exists_lift (u.comp c)
  have e : ∀ t : ℝ, Circle.displacement u (curvePath c c.continuous s t) =
      (H t - H s) / (2 * π) := fun t => by
    rw [Circle.displacement_eq u _ ⟨fun r : I => H ((1 - (r : ℝ)) * s + r * t), by fun_prop⟩
      fun r => hH _]
    simp
  rw [e, e, Circle.lift_add_int_mul H.continuous hH]
  field_simp
  ring

variable {d : ℕ}

/-- Along a path of tuples the product map turns as often as the map along all entries. -/
theorem displacement_productMap (u : C(S, Circle)) {p q : Fin d → S}
    (P : ∀ k, Path (p k) (q k)) {x y : SymmetricProductSpace S d}
    (hp : x = SymmetricProductSpace.mk p) (hq : y = SymmetricProductSpace.mk q) :
    Circle.displacement (ClassExistence.productMap u)
        (((Path.pi P).map SymmetricProductSpace.mk.continuous).cast hp hq) =
      ∑ k, Circle.displacement u (P k) := by
  choose L hL using fun k => Circle.exists_angle u (P k)
  rw [Circle.displacement_eq _ _ ⟨fun r => ∑ k, L k r, by fun_prop⟩ fun r => by
    change Circle.exp (∑ k, L k r) = ClassExistence.productMap u (SymmetricProductSpace.mk _)
    rw [ClassExistence.productMap_mk]
    exact (map_sum Circle.expHom _ _).trans (congrArg _ (funext fun k => hL k r))]
  simp only [ContinuousMap.coe_mk, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => (Circle.displacement_eq u (P k) (L k) (hL k)).symm

/-- Sums over the entries only depend on the unordered tuple. -/
theorem sum_eq_of_mk_eq {G : Type*} [AddCommMonoid G] (g : S → G) {p q : Fin d → S}
    (h : SymmetricProductSpace.mk p = SymmetricProductSpace.mk q) :
    ∑ k, g (p k) = ∑ k, g (q k) := by
  obtain ⟨e, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 h
  exact (Equiv.sum_comp e fun k => g (p k)).symm

variable [PathConnectedSpace S] {a b : Fin d → Circle → S} {x y : SymmetricProductSpace S d}

/-- When every loop pairs with the maps to the circle as a combination of the curves, points of
both tori have arcs along which no map to the circle turns in total. -/
theorem exists_angles (ha : ∀ k, Continuous (a k)) (hb : ∀ k, Continuous (b k))
    (hspan : ∀ c : C(Circle, S), ∃ n m : Fin d → ℤ, ∀ u : C(S, Circle),
      Circle.degree (u.comp c) = ∑ k, n k * Circle.degree (u.comp ⟨a k, ha k⟩) +
        ∑ k, m k * Circle.degree (u.comp ⟨b k, hb k⟩))
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ b)) :
    ∃ s t s' t' : Fin d → ℝ,
      SymmetricProductSpace.mk (fun k => a k (Circle.exp (s k))) = x ∧
      SymmetricProductSpace.mk (fun k => a k (Circle.exp (t k))) = y ∧
      SymmetricProductSpace.mk (fun k => b k (Circle.exp (s' k))) = y ∧
      SymmetricProductSpace.mk (fun k => b k (Circle.exp (t' k))) = x ∧
      ∀ u : C(S, Circle), ∑ k, Circle.displacement u (curvePath (a k) (ha k) (s k) (t k)) +
        ∑ k, Circle.displacement u (curvePath (b k) (hb k) (s' k) (t' k)) = 0 := by
  have hlift : ∀ {c : Fin d → Circle → S}, ∀ z ∈ torus (range ∘ c),
      ∃ ϑ : Fin d → ℝ, SymmetricProductSpace.mk (fun k => c k (Circle.exp (ϑ k))) = z := by
    rintro c z ⟨p, hp, rfl⟩
    have h : ∀ k, ∃ θ : ℝ, c k (Circle.exp θ) = p k := fun k => by
      obtain ⟨v, hv⟩ := hp k
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective v
      exact ⟨θ, hv⟩
    choose ϑ hϑ using h
    exact ⟨ϑ, congrArg _ (funext hϑ)⟩
  obtain ⟨s, hs⟩ := hlift x hx.1
  obtain ⟨t, ht⟩ := hlift y hy.1
  obtain ⟨s', hs'⟩ := hlift y hy.2
  obtain ⟨t', ht'⟩ := hlift x hx.2
  rcases isEmpty_or_nonempty S with hS | ⟨⟨o⟩⟩
  · exact ⟨s, t, s', t', hs, ht, hs', ht', fun u => by
      rw [Finset.sum_eq_zero fun k _ => (IsEmpty.false (a k 1)).elim,
        Finset.sum_eq_zero fun k _ => (IsEmpty.false (a k 1)).elim, add_zero]⟩
  set τ : ∀ z, Path o z := fun z => PathConnectedSpace.somePath o z
  -- the arcs closed to loops at `o`
  choose cA hA using fun k => exists_circle_degree
    (((τ _).trans (curvePath (a k) (ha k) (s k) (t k))).trans (τ _).symm)
  choose cB hB using fun k => exists_circle_degree
    (((τ _).trans (curvePath (b k) (hb k) (s' k) (t' k))).trans (τ _).symm)
  choose nA mA hnA using fun k => hspan (cA k)
  choose nB mB hnB using fun k => hspan (cB k)
  set N : Fin d → ℤ := fun k => ∑ i, nA i k + ∑ i, nB i k
  set M : Fin d → ℤ := fun k => ∑ i, mA i k + ∑ i, mB i k
  have hshift : ∀ {c : Fin d → Circle → S} {ϑ : Fin d → ℝ} (K : Fin d → ℤ),
      SymmetricProductSpace.mk (fun k => c k (Circle.exp (ϑ k + K k * (2 * π)))) =
        SymmetricProductSpace.mk (fun k => c k (Circle.exp (ϑ k))) := fun K =>
    congrArg _ (funext fun k => congrArg _ (Circle.exp_eq_exp.2 ⟨K k, rfl⟩))
  refine ⟨s, fun k => t k + (-N k : ℤ) * (2 * π), s', fun k => t' k + (-M k : ℤ) * (2 * π), hs,
    (hshift _).trans ht, hs', (hshift _).trans ht', fun u => ?_⟩
  have eA : ∀ k, Circle.displacement u
      (curvePath (a k) (ha k) (s k) (t k + (-N k : ℤ) * (2 * π))) =
      Circle.displacement u (curvePath (a k) (ha k) (s k) (t k)) +
        (-N k : ℤ) * Circle.degree (u.comp ⟨a k, ha k⟩) := fun k =>
    displacement_curvePath_add u ⟨a k, ha k⟩ (s k) (t k) (-N k)
  have eB : ∀ k, Circle.displacement u
      (curvePath (b k) (hb k) (s' k) (t' k + (-M k : ℤ) * (2 * π))) =
      Circle.displacement u (curvePath (b k) (hb k) (s' k) (t' k)) +
        (-M k : ℤ) * Circle.degree (u.comp ⟨b k, hb k⟩) := fun k =>
    displacement_curvePath_add u ⟨b k, hb k⟩ (s' k) (t' k) (-M k)
  simp only [eA, eB, Finset.sum_add_distrib]
  -- the turns along the loops are those along the arcs, as the ends cancel
  set φ : S → ℝ := fun z => Circle.displacement u (τ z)
  have hA' : ∀ k, Circle.displacement u (curvePath (a k) (ha k) (s k) (t k)) =
      (Circle.degree (u.comp (cA k)) : ℝ) + φ (a k (Circle.exp (t k))) -
        φ (a k (Circle.exp (s k))) := fun k => by
    rw [← hA k u, Circle.displacement_trans, Circle.displacement_trans, Circle.displacement_symm]
    ring
  have hB' : ∀ k, Circle.displacement u (curvePath (b k) (hb k) (s' k) (t' k)) =
      (Circle.degree (u.comp (cB k)) : ℝ) + φ (b k (Circle.exp (t' k))) -
        φ (b k (Circle.exp (s' k))) := fun k => by
    rw [← hB k u, Circle.displacement_trans, Circle.displacement_trans, Circle.displacement_symm]
    ring
  simp only [hA', hB', Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sum_eq_of_mk_eq φ (ht.trans hs'.symm), sum_eq_of_mk_eq φ (hs.trans ht'.symm)]
  have key : (∑ k, Circle.degree (u.comp (cA k)) + ∑ k, Circle.degree (u.comp (cB k)) : ℤ) =
      ∑ k, N k * Circle.degree (u.comp ⟨a k, ha k⟩) +
        ∑ k, M k * Circle.degree (u.comp ⟨b k, hb k⟩) := by
    simp only [fun k => hnA k u, fun k => hnB k u, N, M, Finset.sum_mul, add_mul,
      Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i k => nA i k * _), Finset.sum_comm (f := fun i k => mA i k * _),
      Finset.sum_comm (f := fun i k => nB i k * _), Finset.sum_comm (f := fun i k => mB i k * _)]
    ring
  have key' := congrArg (fun z : ℤ => (z : ℝ)) key
  push_cast at key' ⊢
  simp only [neg_mul, Finset.sum_neg_distrib] at key' ⊢
  linarith

/-- On a closed surface with commuting loops a loop along which no map to the circle turns is
null homotopic. -/
theorem homotopic_refl_of_displacement {S : Type} [TopologicalSpace S] {g : ℕ}
    (hS : Surface.IsOfType S g 0 0)
    (hcomm : ∀ (o : S) (p q : FundamentalGroup S o), p * q = q * p) {o : S} (γ : Path o o)
    (h : ∀ u : C(S, Circle), Circle.displacement u γ = 0) : γ.Homotopic (Path.refl o) := by
  have := hS.pathConnectedSpace
  have := hS.locallyPathConnectedSpace
  obtain ⟨e⟩ := hS.nonempty_addEquiv_abelianization_of_closed o
  set z : FundamentalGroup S o := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
  have h0 : Additive.ofMul (Abelianization.of z) =
      (0 : Additive (Abelianization (FundamentalGroup S o))) := by
    refine AddCommGroup.eq_zero_of_forall_pairing_eq_zero e (Bruschlinsky.loopPairing o)
      (Bruschlinsky.eq_zero_of_loopPairing_eq_zero o) (hS.finrank_H1.2.2 rfl).ge fun c => ?_
    obtain ⟨u, rfl⟩ := Bruschlinsky.cls_surjective c
    have hrefl : Circle.displacement u (Path.refl o) = 0 := by
      obtain ⟨θ, hθ⟩ := Circle.exp_surjective (u o)
      rw [Circle.displacement_eq u (Path.refl o) (ContinuousMap.const _ θ) fun _ => hθ]
      simp
    have h1 : FundamentalGroup.map u o z = 1 := by
      refine Path.Homotopic.Quotient.eq.2 ?_
      have := homotopic_map_of_displacement_eq u γ (Path.refl o) ((h u).trans hrefl.symm)
      convert this using 1
      exact Path.ext rfl
    rw [Bruschlinsky.loopPairing_cls, h1, map_one]
    rfl
  have hz : z ∈ commutator (FundamentalGroup S o) := by
    rw [← Abelianization.ker_of]
    exact MonoidHom.mem_ker.2 (congrArg Additive.toMul h0)
  have hbot : commutator (FundamentalGroup S o) = ⊥ := by
    rw [eq_bot_iff, commutator_def, Subgroup.commutator_le]
    intro p _ q _
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
    exact hcomm o p q
  rw [hbot, Subgroup.mem_bot] at hz
  exact Path.Homotopic.Quotient.eq.1 hz

end Joined

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g d : ℕ} {a b : Fin d → Circle → S} {x y : SymmetricProductSpace S d}

/-- **A class from arcs.**  Arcs in the two tori from `x` to `y` and back along which no map to
the circle turns in total give a class from `x` to `y`, when the tuples have two or more entries,
or one and the genus is at most one. -/
theorem exists_whitneyClass_of_angles (hS : Surface.IsOfType S g 0 0)
    (hd : 2 ≤ d ∨ (d = 1 ∧ g ≤ 1)) (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    {s t s' t' : Fin d → ℝ}
    (hs : SymmetricProductSpace.mk (fun k => a k (Circle.exp (s k))) = x)
    (ht : SymmetricProductSpace.mk (fun k => a k (Circle.exp (t k))) = y)
    (hs' : SymmetricProductSpace.mk (fun k => b k (Circle.exp (s' k))) = y)
    (ht' : SymmetricProductSpace.mk (fun k => b k (Circle.exp (t' k))) = x)
    (hsum : ∀ u : C(S, Circle),
      ∑ k, Circle.displacement u (curvePath (a k) (ha.continuous k) (s k) (t k)) +
        ∑ k, Circle.displacement u (curvePath (b k) (hb.continuous k) (s' k) (t' k)) = 0) :
    Nonempty (WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y) := by
  have := hS.pathConnectedSpace
  rcases hd with hd | ⟨rfl, hg⟩
  · set A := fun k => curvePath (a k) (ha.continuous k) (s k) (t k)
    set B := fun k => curvePath (b k) (hb.continuous k) (s' k) (t' k)
    obtain ⟨u, hu, -⟩ := ClassExistence.exists_isWhitneyDisk hS hd
      (((Path.pi A).map SymmetricProductSpace.mk.continuous).cast hs.symm ht.symm)
      (((Path.pi B).map SymmetricProductSpace.mk.continuous).cast hs'.symm ht'.symm).symm
      (Tα := torus (range ∘ a)) (Tβ := torus (range ∘ b))
      (fun r => ⟨fun k => A k r, fun k => ⟨_, rfl⟩, rfl⟩)
      (fun r => ⟨fun k => B k (σ r), fun k => ⟨_, rfl⟩, rfl⟩) fun v => by
        refine Joined.homotopic_map_of_displacement_eq _ _ _ ?_
        rw [Circle.displacement_symm, Joined.displacement_productMap,
          Joined.displacement_productMap]
        linarith [hsum v]
    exact ⟨Quot.mk _ ⟨u, hu⟩⟩
  · have hinj : ∀ {p q : Fin 1 → S},
        SymmetricProductSpace.mk p = SymmetricProductSpace.mk q → p 0 = q 0 := fun e => by
      obtain ⟨e', rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 e
      exact congrArg _ (Subsingleton.elim _ _)
    set P := curvePath (a 0) (ha.continuous 0) (s 0) (t 0) with hP
    set Q := (curvePath (b 0) (hb.continuous 0) (s' 0) (t' 0)).cast
      (hinj (ht.trans hs'.symm)) (hinj (hs.trans ht'.symm)) with hQ
    have hnull : (P.trans Q).Homotopic (Path.refl _) :=
      Joined.homotopic_refl_of_displacement hS
        (fun o => SmallGenus.mul_comm_fundamentalGroup hS hg o)
        _ fun u => by
          obtain ⟨L, hL⟩ := Circle.exists_angle u
            (curvePath (b 0) (hb.continuous 0) (s' 0) (t' 0))
          rw [Circle.displacement_trans, Circle.displacement_eq u Q L hL,
            ← Circle.displacement_eq u _ L hL]
          simpa [P, Fin.sum_univ_one] using hsum u
    obtain ⟨u, hu, -⟩ := exists_isWhitneyDisk_one hS hg ha hb hs ht hs' ht' fun G _ Θ hΘ => by
      rw [Fin.sum_univ_one, Fin.sum_univ_one,
        IsPathInvariant.congr Θ (curvePath (b 0) (hb.continuous 0) (s' 0) (t' 0)) Q fun _ => rfl,
        ← hΘ.trans, hΘ.homotopic hnull, hΘ.refl]
    exact ⟨Quot.mk _ ⟨u, hu⟩⟩

/-- **Two points of both tori are joined by a class** when every loop of the closed surface pairs
with the maps to the circle as an integral combination of the curves, and the tuples have two or
more entries, or one and the genus is at most one. -/
theorem exists_whitneyClass_of_span (hS : Surface.IsOfType S g 0 0)
    (hd : 2 ≤ d ∨ (d = 1 ∧ g ≤ 1)) (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hspan : ∀ c : C(Circle, S), ∃ n m : Fin d → ℤ, ∀ u : C(S, Circle),
      Circle.degree (u.comp c) = ∑ k, n k * Circle.degree (u.comp ⟨a k, ha.continuous k⟩) +
        ∑ k, m k * Circle.degree (u.comp ⟨b k, hb.continuous k⟩))
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ b)) :
    Nonempty (WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y) := by
  have := hS.pathConnectedSpace
  obtain ⟨s, t, s', t', hs, ht, hs', ht', hsum⟩ :=
    Joined.exists_angles ha.continuous hb.continuous hspan hx hy
  exact exists_whitneyClass_of_angles hS hd ha hb hs ht hs' ht' hsum

end FurtherProofs.RationalSurgery.FloerAnalysis
