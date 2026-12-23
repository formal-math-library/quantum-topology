/-
The rotation family of a set on which a hyperbolic group acts with quasiconvex stabilisers.
-/
import Canon.Lemmas.GroupTheory.DehnFilling.Projection
import Canon.Lemmas.GroupTheory.DehnFilling.RotationFamily
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# The family of cosets of an action

Let a hyperbolic group `G` act on a set `α` with finitely many orbits, quasiconvex stabilisers and
finite intersections of two stabilisers.  The points of `α` correspond to cosets of the
stabilisers of chosen representatives, and these cosets form a rotation family.

## Main results

* `DehnFilling.exists_isRotationFamily`: the rotation family, with a constant that does not
  depend on the rotation groups.
* `DehnFilling.exists_dist_proj_le_of_finite_inf`: bounded projections of a quasiconvex subgroup.
* `DehnFilling.exists_dist_le_of_finiteIndex`: rotation groups of finite index are cocompact on
  the cosets.
-/

open MulAction Pointwise
open SimpleGraph (mulCayley connected_mulCayley Walk)

namespace DehnFilling

variable (G : Type*) [Group G] {α : Type*} [MulAction G α]

/-- The chosen representative of the orbit of a point. -/
noncomputable def orbitRep (a : α) : α :=
  (Quotient.mk (orbitRel G α) a).out

/-- The elements that carry the representative to the point: a coset of its stabiliser. -/
def carrier (a : α) : Set G :=
  {g | g • orbitRep G a = a}

variable {G}

/-- The representative depends only on the orbit. -/
theorem orbitRep_smul (g : G) (a : α) : orbitRep G (g • a) = orbitRep G a := by
  unfold orbitRep
  exact congrArg Quotient.out (Quotient.sound (orbitRel_apply.2 (mem_orbit a g)))

/-- Every point is a translate of its representative. -/
theorem carrier_nonempty (a : α) : (carrier G a).Nonempty := by
  have h : (orbitRel G α) (orbitRep G a) a := Quotient.mk_out a
  obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1 h)
  exact ⟨g⁻¹, inv_smul_eq_iff.2 hg.symm⟩

/-- The cosets are permuted as the points are. -/
theorem carrier_smul (g : G) (a : α) : carrier G (g • a) = g • carrier G a := by
  ext x
  simp only [carrier, Set.mem_ofPred_eq, orbitRep_smul, Set.mem_smul_set_iff_inv_smul_mem,
    smul_eq_mul, mul_smul]
  rw [inv_smul_eq_iff]

/-- The elements carrying the representative to the point form one coset of its stabiliser. -/
theorem mem_carrier_iff {a : α} {u : G} (hu : u ∈ carrier G a) (x : G) :
    x ∈ carrier G a ↔ u⁻¹ * x ∈ stabilizer G (orbitRep G a) := by
  rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
  simp only [carrier, Set.mem_ofPred_eq] at hu ⊢
  rw [hu]

/-- A conjugate of the stabiliser of a representative is the stabiliser of the point. -/
theorem mem_stabilizer_carrier_iff {a : α} {u : G} (hu : u ∈ carrier G a) (x : G) :
    u⁻¹ * x * u ∈ stabilizer G (orbitRep G a) ↔ x ∈ stabilizer G a := by
  simp only [carrier, Set.mem_ofPred_eq] at hu
  rw [mem_stabilizer_iff, mem_stabilizer_iff, mul_smul, hu, mul_smul, inv_smul_eq_iff, hu]

/-- There are finitely many representatives. -/
theorem finite_range_orbitRep [Finite (orbitRel.Quotient G α)] :
    (Set.range (orbitRep G : α → α)).Finite :=
  (Set.finite_range (Quotient.out : orbitRel.Quotient G α → α)).subset
    (by rintro _ ⟨a, rfl⟩; exact ⟨_, rfl⟩)

variable [PseudoMetricSpace G] [IsIsometricSMul G G] {S : Set G} {δ : ℝ}

/-- The cosets of an action with finitely many orbits, quasiconvex stabilisers and finite
intersections of two stabilisers form a rotation family. -/
theorem exists_isRotationFamily
    (hdist : ∀ a b : G, dist a b = ((mulCayley S).dist a b : ℝ))
    (hS : Subgroup.closure S = ⊤) (hfin : S.Finite)
    (hδ : ∀ x y z w : G, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ) (hδ0 : 0 ≤ δ)
    [Finite (orbitRel.Quotient G α)] (hqc : ∀ a : α, (stabilizer G a).IsQuasiconvex S)
    (hmal : ∀ a b : α, a ≠ b → ((stabilizer G a ⊓ stabilizer G b : Subgroup G) : Set G).Finite) :
    ∃ (C : ℝ) (π : α → G → G), ∀ (N : α → Subgroup G) (L : ℝ),
      (∀ a, N a ≤ stabilizer G a) → (∀ (g : G) a, ∀ h ∈ N a, g * h * g⁻¹ ∈ N (g • a)) →
      (∀ a, ∀ h ∈ N (orbitRep G a), h ≠ 1 → L ≤ dist 1 h) →
      IsRotationFamily (carrier G) π N C L := by
  classical
  choose κ hκ using fun a => (hqc a).exists_walk_bound hS
  obtain ⟨K, hK⟩ := ((finite_range_orbitRep (G := G) (α := α)).image κ).bddAbove
  have hκK : ∀ a : α, ∀ x ∈ stabilizer G (orbitRep G a), ∀ y ∈ stabilizer G (orbitRep G a),
      ∀ p : (mulCayley S).Walk x y, p.length = (mulCayley S).dist x y →
      ∀ v ∈ p.support, ∃ z ∈ stabilizer G (orbitRep G a), (mulCayley S).dist v z ≤ K :=
    fun a x hx y hy p hp v hv => by
      obtain ⟨z, hz, hd⟩ := hκ _ x hx y hy p hp v hv
      exact ⟨z, hz, hd.trans (hK ⟨_, ⟨a, rfl⟩, rfl⟩)⟩
  choose R hR using fun ab : α × α => exists_dist_proj_le_of_finite hdist hS hfin hδ hδ0
    (hκK ab.1) (hκK ab.2)
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, ∀ a b : α,
      R (orbitRep G a, orbitRep G b) ≤ R₀ := by
    obtain ⟨R₀, hR₀⟩ := (((finite_range_orbitRep (G := G) (α := α)).prod
      (finite_range_orbitRep (G := G) (α := α))).image R).bddAbove
    exact ⟨R₀, fun a b => hR₀ ⟨(_, _), ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩, rfl⟩⟩
  have hidem : ∀ a : α, orbitRep G (orbitRep G a) = orbitRep G a := fun a => by
    obtain ⟨g, hg⟩ := carrier_nonempty (G := G) a
    conv_rhs => rw [← hg, orbitRep_smul]
  have hex : ∀ (a : α) (x : G), ∃ p ∈ carrier G a, ∀ y ∈ carrier G a, dist x p ≤ dist x y := by
    intro a x
    obtain ⟨u, hu⟩ := carrier_nonempty (G := G) a
    have h : ∃ d, ∃ p ∈ carrier G a, (mulCayley S).dist x p = d := ⟨_, u, hu, rfl⟩
    obtain ⟨p, hp, hpd⟩ := Nat.find_spec h
    refine ⟨p, hp, fun y hy => ?_⟩
    rw [hdist, hdist, hpd]
    exact_mod_cast Nat.find_min' h ⟨y, hy, rfl⟩
  choose π hπ hπ' using hex
  set C := max (max (4 * ((K : ℝ) + δ + 1) + δ) R₀) 1
  have hC1 : 4 * ((K : ℝ) + δ + 1) + δ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC2 : R₀ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨C, π, fun N L hN hconj hL => ?_⟩
  have hA : ∀ a : α, ∀ x ∈ carrier G a, ∀ y ∈ carrier G a, ∀ p : (mulCayley S).Walk x y,
      p.length = (mulCayley S).dist x y → ∀ v ∈ p.support,
      ∃ z ∈ carrier G a, (mulCayley S).dist v z ≤ K := by
    intro a x hx y hy p hp v hv
    obtain ⟨u, hu⟩ := carrier_nonempty (G := G) a
    obtain ⟨z, hz, hd⟩ := exists_near_coset hS (hκK a) u ((mem_carrier_iff hu x).1 hx)
      ((mem_carrier_iff hu y).1 hy) p hp hv
    exact ⟨z, (mem_carrier_iff hu z).2 hz, hd⟩
  exact
    { one_le := le_max_right _ _
      smul_eq := carrier_smul
      proj_mem := hπ
      dist_proj_le := hπ'
      contracting := fun a x y =>
        (dist_proj_le_or_contracting hdist hS hδ hδ0 (hA a) (hπ a x) (hπ a y) (hπ' a x)
          (hπ' a y)).imp (fun h => h.trans hC1) fun h => h.trans (by linarith)
      proj_bounded := fun a b hab y hy z hz => by
        obtain ⟨u, hu⟩ := carrier_nonempty (G := G) a
        obtain ⟨v, hv⟩ := carrier_nonempty (G := G) b
        refine le_trans ?_ ((hR₀ a b).trans hC2)
        have h := hR (orbitRep G a, orbitRep G b) u v
        simp only [hidem] at h
        refine h ((hmal a b hab).subset fun x hx => ⟨(mem_stabilizer_carrier_iff hu x).1 hx.1,
          (mem_stabilizer_carrier_iff hv x).1 hx.2⟩) y z _ _ ((mem_carrier_iff hv y).1 hy)
          ((mem_carrier_iff hv z).1 hz) ((mem_carrier_iff hu _).1 (hπ a y))
          ((mem_carrier_iff hu _).1 (hπ a z))
          (fun w hw => hπ' a y w ((mem_carrier_iff hu w).2 hw))
          (fun w hw => hπ' a z w ((mem_carrier_iff hu w).2 hw))
      conj_mem := hconj
      smul_eq_self := fun a h hh => hN a hh
      le_dist_smul := fun a h hh hh1 y hy => by
        have e : y⁻¹ • a = orbitRep G a := inv_smul_eq_iff.2 (Eq.symm hy)
        have h1 : y⁻¹ * h * y ∈ N (orbitRep G a) := by
          simpa [e] using hconj y⁻¹ a h hh
        have h2 := hL a _ h1 fun h2 => hh1 (by
          rw [show h = y * (y⁻¹ * h * y) * y⁻¹ by simp [mul_assoc], h2]; simp)
        rw [← dist_smul y⁻¹, smul_eq_mul, smul_eq_mul, smul_eq_mul, inv_mul_cancel]
        rwa [← mul_assoc] }

omit [IsIsometricSMul G G] in
/-- A quasiconvex subgroup projects boundedly on the cosets whose stabilisers meet it in a finite
set. -/
theorem exists_dist_proj_le_of_finite_inf
    (hdist : ∀ a b : G, dist a b = ((mulCayley S).dist a b : ℝ))
    (hS : Subgroup.closure S = ⊤) (hfin : S.Finite)
    (hδ : ∀ x y z w : G, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ) (hδ0 : 0 ≤ δ)
    [Finite (orbitRel.Quotient G α)] (hqc : ∀ a : α, (stabilizer G a).IsQuasiconvex S)
    {H : Subgroup G} (hH : H.IsQuasiconvex S) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ π : α → G → G, (∀ a x, π a x ∈ carrier G a) →
      (∀ a x, ∀ y ∈ carrier G a, dist x (π a x) ≤ dist x y) →
      ∀ a, ((stabilizer G a ⊓ H : Subgroup G) : Set G).Finite → ∀ y ∈ H, ∀ z ∈ H,
        dist (π a y) (π a z) ≤ R := by
  obtain ⟨μ, hμ⟩ := hH.exists_walk_bound hS
  choose κ hκ using fun a => (hqc a).exists_walk_bound hS
  choose R hR using fun r : α => exists_dist_proj_le_of_finite hdist hS hfin hδ hδ0
    (P := stabilizer G r) (Q := H) (κ := κ r + μ)
    (fun a ha b hb p hp v hv => by
      obtain ⟨x, hx, hd⟩ := hκ r a ha b hb p hp v hv
      exact ⟨x, hx, hd.trans (Nat.le_add_right _ _)⟩)
    (fun a ha b hb p hp v hv => by
      obtain ⟨x, hx, hd⟩ := hμ a ha b hb p hp v hv
      exact ⟨x, hx, hd.trans (Nat.le_add_left _ _)⟩)
  obtain ⟨R₀, hR₀⟩ := ((finite_range_orbitRep (G := G) (α := α)).image R).bddAbove
  refine ⟨max R₀ 0, le_max_right _ _, fun π hπ hπ' a hfinite y hy z hz => ?_⟩
  obtain ⟨u, hu⟩ := carrier_nonempty (G := G) a
  exact (hR (orbitRep G a) u 1
    (hfinite.subset fun w hw => ⟨(mem_stabilizer_carrier_iff hu w).1 hw.1, by simpa using hw.2⟩)
    y z _ _ (by simpa using hy) (by simpa using hz)
    ((mem_carrier_iff hu _).1 (hπ a y)) ((mem_carrier_iff hu _).1 (hπ a z))
    (fun w hw => hπ' a y w ((mem_carrier_iff hu w).2 hw))
    (fun w hw => hπ' a z w ((mem_carrier_iff hu w).2 hw))).trans
      ((hR₀ ⟨_, ⟨a, rfl⟩, rfl⟩).trans (le_max_left _ _))

/-- Rotation groups of finite index bring any two points of a coset within bounded distance. -/
theorem exists_dist_le_of_finiteIndex [Finite (orbitRel.Quotient G α)]
    (N : α → Subgroup G) (hconj : ∀ (g : G) a, ∀ h ∈ N a, g * h * g⁻¹ ∈ N (g • a))
    (hindex : ∀ a, (N a).relIndex (stabilizer G a) ≠ 0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ a : α, ∀ y ∈ carrier G a, ∀ z ∈ carrier G a,
      ∃ h ∈ N a, dist z (h • y) ≤ D := by
  classical
  have hT : ∀ r : α, ∃ T : Finset G, ∀ s ∈ stabilizer G r, ∃ t ∈ T, t⁻¹ * s ∈ N r := by
    intro r
    have : ((N r).subgroupOf (stabilizer G r)).FiniteIndex := ⟨hindex r⟩
    have : Finite (stabilizer G r ⧸ (N r).subgroupOf (stabilizer G r)) :=
      Subgroup.finite_quotient_of_finiteIndex
    refine ⟨(Set.finite_range fun q : stabilizer G r ⧸ (N r).subgroupOf (stabilizer G r) =>
      (q.out : G)).toFinset, fun s hs => ?_⟩
    refine ⟨_, (Set.Finite.mem_toFinset _).2 ⟨QuotientGroup.mk ⟨s, hs⟩, rfl⟩, ?_⟩
    have h := QuotientGroup.mk_out_eq_mul ((N r).subgroupOf (stabilizer G r)) ⟨s, hs⟩
    obtain ⟨⟨k, hk⟩, hk'⟩ := h
    rw [Subgroup.mem_subgroupOf] at hk
    simp only [hk']
    simpa [mul_assoc] using inv_mem hk
  choose T hT using hT
  obtain ⟨D, hD⟩ := (((finite_range_orbitRep (G := G) (α := α)).biUnion
    fun r _ => (T r).finite_toSet).image fun t => dist (1 : G) t).bddAbove
  refine ⟨max D 0, le_max_right _ _, fun a y hy z hz => ?_⟩
  obtain ⟨t, ht, hts⟩ := hT _ (z⁻¹ * y) ((mem_carrier_iff hz y).1 hy)
  have e : y • orbitRep G a = a := hy
  refine ⟨y * (t⁻¹ * (z⁻¹ * y))⁻¹ * y⁻¹, e ▸ hconj y _ _ (inv_mem hts), ?_⟩
  have e2 : (y * (t⁻¹ * (z⁻¹ * y))⁻¹ * y⁻¹) • y = z * t := by simp [mul_assoc]
  rw [e2, ← dist_smul z⁻¹, smul_eq_mul, smul_eq_mul, inv_mul_cancel, inv_mul_cancel_left]
  exact (hD ⟨t, Set.mem_biUnion ⟨a, rfl⟩ ht, rfl⟩).trans (le_max_left _ _)

end DehnFilling
