/-
Existence of the exchange of two sectors, from Haag duality for cones.
-/
import Canon.Lemmas.Analysis.CStarAlgebra.PureState
import Canon.Lemmas.FurtherTheory.WalkerWangExchange.ConeRays
import Canon.Lemmas.HigherFusion.WalkerWang.Boundary.ExchangeLaws

/-!
# Two sectors have exactly one exchange

In a representation with Haag duality for cones two transporters into one cone differ by an
element of the von Neumann algebra of that cone. So the product that defines the exchange does
not depend on the transporters into two disjoint cones. Two pairs of cones in the same order are
compared through a third pair: pushed far enough, each pair lies in a pair of disjoint cones that
surrounds the third.

## Main results

* `HigherFusion.WalkerWang.existsUnique_isExchange`
* `HigherFusion.WalkerWang.coe_auxiliaryAlgebra_eq_closure`: the auxiliary algebra from the
  commutants of the observables outside the cones.
-/

open Quantum.Lattice FurtherTheory.WalkerWangExchange

namespace HigherFusion.WalkerWang

namespace Cone

variable {θ₀ : ℝ}

/-- Pushed far enough a cone lies in every cone whose directions surround its own. -/
theorem exists_sites_push_subset (C D : Cone θ₀) (hs : D.start < C.start)
    (hf : C.finish < D.finish) : ∃ N, ∀ t, N ≤ t → (C.push t).sites ⊆ D.sites := by
  obtain ⟨R, hR⟩ := inCone_of_near D hs hf ‖apexComplex C - apexComplex D‖
  obtain ⟨N, -, hN⟩ := exists_of_inCone_push C R
  refine ⟨N, fun t ht s h => ?_⟩
  obtain ⟨u, hu, r, hr, hp⟩ := hN t ht _ ((mem_sites_iff _ s).1 h)
  refine (mem_sites_iff D s).2 (hR _ u r hu.1.le hu.2.le hr ?_)
  rw [hp, add_sub_add_right_eq_sub]

/-- A cone lies in the cones with the same apex and more directions. -/
theorem sites_subset_of_apex_eq {C D : Cone θ₀} (h : C.apex = D.apex) (hs : D.start ≤ C.start)
    (hf : C.finish ≤ D.finish) : C.sites ⊆ D.sites := by
  rintro s ⟨t, ht, r, hr, hx, hy⟩
  exact ⟨t, ⟨hs.trans_lt ht.1, ht.2.trans_le hf⟩, r, hr, h ▸ hx, h ▸ hy⟩

/-- Two pairs of cones in the same order, the first cone before the second, are pushed into pairs of
disjoint cones that surround one pair `E`, `F`. -/
theorem exists_comparison_of_lt {L₁ U₁ L₂ U₂ : Cone θ₀} (h₁ : L₁.finish < U₁.start)
    (h₂ : L₂.finish < U₂.start) : ∃ E F : Cone θ₀, ∀ L U : Cone θ₀,
      (L = L₁ ∧ U = U₁) ∨ (L = L₂ ∧ U = U₂) → ∃ D G : Cone θ₀, Disjoint D.sites G.sites ∧
        E.sites ⊆ D.sites ∧ F.sites ⊆ G.sites ∧
          ∃ N, ∀ t, N ≤ t → (L.push t).sites ⊆ D.sites ∧ (U.push t).sites ⊆ G.sites := by
  set x₁ := (L₁.finish + U₁.start) / 2 with hx₁
  set x₂ := (L₂.finish + U₂.start) / 2 with hx₂
  set a := (θ₀ + min L₁.start L₂.start) / 2 with ha
  set b := (max U₁.finish U₂.finish + (θ₀ + 2 * Real.pi)) / 2 with hb
  have hmin : θ₀ < min L₁.start L₂.start := lt_min L₁.lt_start L₂.lt_start
  have hmax : max U₁.finish U₂.finish < θ₀ + 2 * Real.pi := max_lt U₁.finish_lt U₂.finish_lt
  have ha₁ : a < L₁.start := by linarith [min_le_left L₁.start L₂.start]
  have ha₂ : a < L₂.start := by linarith [min_le_right L₁.start L₂.start]
  have hb₁ : U₁.finish < b := by linarith [le_max_left U₁.finish U₂.finish]
  have hb₂ : U₂.finish < b := by linarith [le_max_right U₁.finish U₂.finish]
  have hL₁ := L₁.start_lt_finish
  have hL₂ := L₂.start_lt_finish
  have hU₁ := U₁.start_lt_finish
  have hU₂ := U₂.start_lt_finish
  have hax : a < min x₁ x₂ := lt_min (by linarith) (by linarith)
  have hxb : max x₁ x₂ < b := max_lt (by linarith) (by linarith)
  refine ⟨⟨(0, 0), a, min x₁ x₂, by linarith, hax, ?_⟩,
    ⟨(0, 0), max x₁ x₂, b, ?_, hxb, by linarith⟩, ?_⟩
  · linarith [min_le_left x₁ x₂]
  · linarith [le_max_left x₁ x₂]
  · have key : ∀ (L U : Cone θ₀) (x : ℝ), a < L.start → L.finish < x → x < U.start →
        U.finish < b → ∀ (hE hE' hE'' hF hF' hF''), min x₁ x₂ ≤ x → x ≤ max x₁ x₂ →
        ∃ D G : Cone θ₀, Disjoint D.sites G.sites ∧
          (⟨(0, 0), a, min x₁ x₂, hE, hE', hE''⟩ : Cone θ₀).sites ⊆ D.sites ∧
          (⟨(0, 0), max x₁ x₂, b, hF, hF', hF''⟩ : Cone θ₀).sites ⊆ G.sites ∧
          ∃ N, ∀ t, N ≤ t → (L.push t).sites ⊆ D.sites ∧ (U.push t).sites ⊆ G.sites := by
      intro L U x hL hLx hxU hU hE hE' hE'' hF hF' hF'' hx hx'
      have hL' := L.start_lt_finish
      have hU' := U.start_lt_finish
      let D : Cone θ₀ := ⟨(0, 0), a, x, hE, by linarith, by linarith⟩
      let G : Cone θ₀ := ⟨(0, 0), x, b, by linarith, by linarith, hF''⟩
      obtain ⟨N, hN⟩ := L.exists_sites_push_subset D hL hLx
      obtain ⟨N', hN'⟩ := U.exists_sites_push_subset G hxU hU
      exact ⟨D, G, (disjoint_sites_of_finish_le_start G D rfl le_rfl).symm,
        sites_subset_of_apex_eq rfl le_rfl hx, sites_subset_of_apex_eq rfl hx' le_rfl, max N N',
        fun t ht => ⟨hN t (le_of_max_le_left ht), hN' t (le_of_max_le_right ht)⟩⟩
    rintro L U (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact key L U x₁ ha₁ (by linarith) (by linarith) hb₁ _ _ _ _ _ _ (min_le_left _ _)
        (le_max_left _ _)
    · exact key L U x₂ ha₂ (by linarith) (by linarith) hb₂ _ _ _ _ _ _ (min_le_right _ _)
        (le_max_right _ _)

/-- The same for pairs of cones in the order of an exchange. -/
theorem ComesAfter.exists_comparison {ccw : Bool} {C₁ C₁' C₂ C₂' : Cone θ₀}
    (h₁ : C₁.ComesAfter ccw C₁') (h₂ : C₂.ComesAfter ccw C₂') : ∃ E E' : Cone θ₀, ∀ C C' : Cone θ₀,
      (C = C₁ ∧ C' = C₁') ∨ (C = C₂ ∧ C' = C₂') → ∃ D D' : Cone θ₀, Disjoint D.sites D'.sites ∧
        E.sites ⊆ D.sites ∧ E'.sites ⊆ D'.sites ∧
          ∃ N, ∀ t, N ≤ t → (C.push t).sites ⊆ D.sites ∧ (C'.push t).sites ⊆ D'.sites := by
  cases ccw
  · exact exists_comparison_of_lt h₁.2 h₂.2
  · obtain ⟨E, F, h⟩ := exists_comparison_of_lt (L₁ := C₁') (U₁ := C₁) (L₂ := C₂') (U₂ := C₂)
      h₁.2 h₂.2
    refine ⟨F, E, fun C C' hC => ?_⟩
    obtain ⟨D, G, hd, hE, hF, N, hN⟩ := h C' C (hC.imp And.symm And.symm)
    exact ⟨G, D, hd.symm, hF, hE, N, fun t ht => (hN t ht).symm⟩

end Cone

variable {M : Type} [Fintype M] [DecidableEq M] {T : FusionTheory M} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset Site, VolumeOp (localDim T) X →⋆ₐ[ℂ] A}
  {hι : IsQuasiLocalAlgebra (localDim T) ι}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {θ₀ : ℝ}
  {ρ σ : auxiliaryAlgebra hι π θ₀ →⋆ₐ[ℂ] auxiliaryAlgebra hι π θ₀}

/-- With Haag duality for cones the von Neumann algebra of a cone is the commutant of the
observables outside it. -/
theorem mem_regionVonNeumann_iff_commute
    (hH : ∀ (C : Cone θ₀) (y : H →L[ℂ] H), (∀ a ∈ hι.regionAlgebra C.sitesᶜ, Commute y (π a)) →
      y ∈ regionVonNeumann hι π C.sites)
    (C : Cone θ₀) {y : H →L[ℂ] H} :
    y ∈ regionVonNeumann hι π C.sites ↔ ∀ a ∈ hι.regionAlgebra C.sitesᶜ, Commute y (π a) :=
  ⟨fun hy _ ha => StarAlgHom.commute_of_mem_generatedVonNeumannAlgebra hy fun b =>
    (commute_of_mem_regionAlgebra hι disjoint_compl_right b.2 ha).map π, hH C y⟩

/-- With Haag duality for cones the auxiliary algebra is the norm closure of the union, over the
cones that avoid the forbidden direction, of the commutants of the observables outside the cone. -/
theorem coe_auxiliaryAlgebra_eq_closure
    (hH : ∀ (C : Cone θ₀) (y : H →L[ℂ] H), (∀ a ∈ hι.regionAlgebra C.sitesᶜ, Commute y (π a)) →
      y ∈ regionVonNeumann hι π C.sites) :
    (auxiliaryAlgebra hι π θ₀ : Set (H →L[ℂ] H)) =
      closure (⋃ C : Cone θ₀, {y | ∀ a ∈ hι.regionAlgebra C.sitesᶜ, Commute y (π a)}) := by
  refine Set.Subset.antisymm (fun x hx => ?_) (closure_minimal (Set.iUnion_subset fun C y hy =>
    mem_auxiliaryAlgebra_of_cone hι π C (hH C y hy)) (StarSubalgebra.isClosed_topologicalClosure _))
  refine closure_mono ?_ (closure_subtype.1 (dense_cone (⟨x, hx⟩ : auxiliaryAlgebra hι π θ₀)))
  rintro _ ⟨y, ⟨C, hC⟩, rfl⟩
  exact Set.mem_iUnion.2 ⟨C, (mem_regionVonNeumann_iff_commute hH C).1 hC⟩

/-- A transporter into a cone is one into every larger cone. -/
theorem IsTransporter.mono {C D : Cone θ₀} {u : auxiliaryAlgebra hι π θ₀}
    (hu : IsTransporter hι π ρ C u) (h : C.sites ⊆ D.sites) : IsTransporter hι π ρ D u :=
  ⟨hu.1, fun x a ha => hu.2.1 x a (regionAlgebra_mono hι (Set.compl_subset_compl.2 h) ha),
    fun C' hC' => hu.2.2 C' (hC'.mono_right h)⟩

/-- With Haag duality for cones two transporters into one cone differ by an element of its von
Neumann algebra. -/
theorem IsTransporter.mul_star_mem
    (hH : ∀ (C : Cone θ₀) (y : H →L[ℂ] H), (∀ a ∈ hι.regionAlgebra C.sitesᶜ, Commute y (π a)) →
      y ∈ regionVonNeumann hι π C.sites)
    {C : Cone θ₀} {u v : auxiliaryAlgebra hι π θ₀} (hu : IsTransporter hι π ρ C u)
    (hv : IsTransporter hι π ρ C v) :
    ((v * star u : auxiliaryAlgebra hι π θ₀) : H →L[ℂ] H) ∈ regionVonNeumann hι π C.sites := by
  refine hH C _ fun a ha => ?_
  have h : v * star u * ⟨π a, apply_mem_auxiliaryAlgebra hι π θ₀ a⟩ =
      ⟨π a, apply_mem_auxiliaryAlgebra hι π θ₀ a⟩ * (v * star u) := by
    have hx : (⟨π a, apply_mem_auxiliaryAlgebra hι π θ₀ a⟩ : auxiliaryAlgebra hι π θ₀) ∈
        outsideElements hι π C := Or.inl ⟨a, ha, rfl⟩
    rw [mul_assoc, hu.apply_star hx, ← mul_assoc, hv.apply_mul hx, mul_assoc]
  exact congrArg Subtype.val h

/-- With Haag duality for cones the product that defines the exchange does not depend on the
transporters into two disjoint cones. -/
theorem IsTransporter.exchange_eq
    (hH : ∀ (C : Cone θ₀) (y : H →L[ℂ] H), (∀ a ∈ hι.regionAlgebra C.sitesᶜ, Commute y (π a)) →
      y ∈ regionVonNeumann hι π C.sites)
    {D D' : Cone θ₀} (hd : Disjoint D.sites D'.sites) {u u' v v' : auxiliaryAlgebra hι π θ₀}
    (hu : IsTransporter hι π ρ D u) (hu' : IsTransporter hι π ρ D u')
    (hv : IsTransporter hι π σ D' v) (hv' : IsTransporter hι π σ D' v') :
    star (σ u) * star v * u * ρ v = star (σ u') * star v' * u' * ρ v' := by
  set y := u' * star u with hy
  set z := v' * star v with hz
  have ey : u' = y * u := by rw [hy, mul_assoc, Unitary.star_mul_self_of_mem hu.1, mul_one]
  have ez : v' = z * v := by rw [hz, mul_assoc, Unitary.star_mul_self_of_mem hv.1, mul_one]
  have hyu : y ∈ unitary (auxiliaryAlgebra hι π θ₀) := mul_mem hu'.1 (Unitary.star_mem hu.1)
  have hzu : z ∈ unitary (auxiliaryAlgebra hι π θ₀) := mul_mem hv'.1 (Unitary.star_mem hv.1)
  have hyD : y ∈ outsideElements hι π D' := Or.inr ⟨D, hd, hu.mul_star_mem hH hu'⟩
  have hzD : z ∈ outsideElements hι π D := Or.inr ⟨D', hd.symm, hv.mul_star_mem hH hv'⟩
  have e₁ : u * ρ z = z * u := hu.apply_mul hzD
  have e₂ : star (σ y) * star v = star v * star y := by
    rw [← star_mul, ← star_mul, hv.apply_mul hyD]
  have e₃ : y * z = z * y := by
    calc y * z = u' * (star u * z) := by rw [hy, mul_assoc]
      _ = z * y := by rw [hu.apply_star hzD, ← mul_assoc, hu'.apply_mul hzD, mul_assoc, hy]
  clear_value y z
  calc star (σ u) * star v * u * ρ v
      = star (σ u) * star v * (star y * (star z * z) * y) * u * ρ v := by
        rw [Unitary.star_mul_self_of_mem hzu, mul_one, Unitary.star_mul_self_of_mem hyu, mul_one]
    _ = star (σ u) * (star v * star y) * star z * (z * y) * u * ρ v := by simp only [mul_assoc]
    _ = star (σ u) * (star (σ y) * star v) * star z * (y * z) * u * ρ v := by rw [e₂, e₃]
    _ = star (σ u) * star (σ y) * star v * star z * y * (z * u) * ρ v := by simp only [mul_assoc]
    _ = star (σ u) * star (σ y) * star v * star z * y * (u * ρ z) * ρ v := by rw [e₁]
    _ = star (σ u') * star v' * u' * ρ v' := by
        rw [ey, ez, map_mul, map_mul, star_mul, star_mul]
        simp only [mul_assoc]

/-- In a representation with Haag duality for cones any two sectors have exactly one exchange, for
each orientation. -/
theorem existsUnique_isExchange
    (hH : ∀ (C : Cone θ₀) (y : H →L[ℂ] H), (∀ a ∈ hι.regionAlgebra C.sitesᶜ, Commute y (π a)) →
      y ∈ regionVonNeumann hι π C.sites)
    (ccw : Bool) (hρ : IsSector hι π ρ) (hσ : IsSector hι π σ) :
    ∃! ε, IsExchange hι π ccw ρ σ ε := by
  obtain ⟨C₀, C₀', h₀⟩ := Cone.exists_comesAfter θ₀ ccw
  have key : ∀ C C' : Cone θ₀, C.ComesAfter ccw C' → ∃ N, ∀ t, N ≤ t → ∃ N₀, ∀ t₀, N₀ ≤ t₀ →
      ∀ u v u₀ v₀, IsTransporter hι π ρ (C.push t) u → IsTransporter hι π σ (C'.push t) v →
        IsTransporter hι π ρ (C₀.push t₀) u₀ → IsTransporter hι π σ (C₀'.push t₀) v₀ →
          star (σ u₀) * star v₀ * u₀ * ρ v₀ = star (σ u) * star v * u * ρ v := by
    intro C C' hC
    obtain ⟨E, E', hE⟩ := h₀.exists_comparison hC
    obtain ⟨D, D', hd, hED, hED', N, hN⟩ := hE C C' (Or.inr ⟨rfl, rfl⟩)
    obtain ⟨D₀, D₀', hd₀, hED₀, hED₀', N₀, hN₀⟩ := hE C₀ C₀' (Or.inl ⟨rfl, rfl⟩)
    obtain ⟨p, hp⟩ := hρ.transportable E
    obtain ⟨q, hq⟩ := hσ.transportable E'
    exact ⟨N, fun t ht => ⟨N₀, fun t₀ ht₀ u v u₀ v₀ hu hv hu₀ hv₀ =>
      (IsTransporter.exchange_eq hH hd₀ (hu₀.mono (hN₀ t₀ ht₀).1) (hp.mono hED₀)
        (hv₀.mono (hN₀ t₀ ht₀).2) (hq.mono hED₀')).trans
      (IsTransporter.exchange_eq hH hd (hp.mono hED) (hu.mono (hN t ht).1) (hq.mono hED')
        (hv.mono (hN t ht).2))⟩⟩
  obtain ⟨N, hN⟩ := key C₀ C₀' h₀
  obtain ⟨N₀, hN₀⟩ := hN N le_rfl
  obtain ⟨u, hu⟩ := hρ.transportable (C₀.push N)
  obtain ⟨v, hv⟩ := hσ.transportable (C₀'.push N)
  have hε : IsExchange hι π ccw ρ σ (star (σ u) * star v * u * ρ v) := by
    refine ⟨hρ, hσ, fun C C' hC => ?_⟩
    obtain ⟨L, hL⟩ := key C C' hC
    refine ⟨L, fun t ht a b ha hb => ?_⟩
    obtain ⟨L₀, hL₀⟩ := hL t ht
    obtain ⟨u₀, hu₀⟩ := hρ.transportable (C₀.push (max N₀ L₀))
    obtain ⟨v₀, hv₀⟩ := hσ.transportable (C₀'.push (max N₀ L₀))
    exact (hN₀ _ (le_max_left _ _) u v u₀ v₀ hu hv hu₀ hv₀).symm.trans
      (hL₀ _ (le_max_right _ _) a b u₀ v₀ ha hb hu₀ hv₀)
  refine ⟨_, hε, fun ε' hε' => ?_⟩
  obtain ⟨L, hL⟩ := hε.2.2 C₀ C₀' h₀
  obtain ⟨L', hL'⟩ := hε'.2.2 C₀ C₀' h₀
  obtain ⟨u₀, hu₀⟩ := hρ.transportable (C₀.push (max L L'))
  obtain ⟨v₀, hv₀⟩ := hσ.transportable (C₀'.push (max L L'))
  exact (hL' _ (le_max_right _ _) u₀ v₀ hu₀ hv₀).trans
    (hL _ (le_max_left _ _) u₀ v₀ hu₀ hv₀).symm

end HigherFusion.WalkerWang
