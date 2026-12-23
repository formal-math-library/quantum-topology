/-
Finite images of quasiconvex stabilisers in a quotient, by induction on the height.
-/
import Canon.Lemmas.GroupTheory.DehnFilling.CoreFamily
import Canon.Lemmas.GroupTheory.DehnFilling.QuasiconvexImage
import Mathlib.GroupTheory.ResiduallyFinite

/-!
# Finite images of quasiconvex subgroups

Let a word-hyperbolic group act with finitely many orbits and quasiconvex stabilisers. Two
properties are carried along: one of the whole group that survives some deep filling below any
threshold (in the application: acting properly and cocompactly on a halfspace system), and one of
the stabilisers that makes them residually finite and survives all deep fillings whose quotient
has the first (separable quasiconvex subgroups). Only one filling of the whole malnormal core is
chosen, so the points of one maximal set need not agree on anything. It lowers the height and
keeps the stabilisers quasiconvex and finitely many given elements outside products of two of
them. By induction some normal subgroup meets every stabiliser in finite index and still keeps
the elements outside the products (compare the appendix of Agol, Groves and Manning to Agol's
paper on the virtual Haken conjecture).

## Main definitions

* `DehnFilling.IsFillable`: a pair of properties that pass to deep fillings.

## Main results

* `DehnFilling.exists_filling_step`: one filling lowers the height.
* `DehnFilling.exists_normal_finite_image`: the normal subgroup with finite images.
-/

open MulAction Pointwise Subgroup
open CubeComplex.Filling (OrbitNode orbitNode orbitNode_surjective coe_smul_orbitNode
  stabilizer_orbitNode finite_orbits_orbitNode)

universe u

namespace DehnFilling

/-- Properties `Amb` of a group and `Good` of its stabilisers that pass to deep fillings: `Amb`
passes to some filling below each threshold, `Good` to every deep filling that has `Amb`. -/
structure IsFillable (Amb Good : ∀ (H : Type u) [Group H], Prop) : Prop where
  /-- The groups with the second property are residually finite. -/
  residuallyFinite : ∀ {H : Type u} [Group H], Group.IsWordHyperbolic H → Good H →
    Group.ResiduallyFinite H
  /-- The first property is invariant under isomorphism. -/
  amb_of_mulEquiv : ∀ {H H' : Type u} [Group H] [Group H'], Group.IsWordHyperbolic H → Amb H →
    (H ≃* H') → Amb H'
  /-- The second property is invariant under isomorphism. -/
  good_of_mulEquiv : ∀ {H H' : Type u} [Group H] [Group H'], Group.IsWordHyperbolic H → Good H →
    (H ≃* H') → Good H'
  /-- The first property passes to quasiconvex subgroups. -/
  amb_subgroup : ∀ {H : Type u} [Group H] {T : Set H}, Group.IsWordHyperbolic H → Amb H →
    T.Finite → Subgroup.closure T = ⊤ → ∀ K : Subgroup H, K.IsQuasiconvex T → Amb K
  /-- The second property passes to quasiconvex subgroups. -/
  good_subgroup : ∀ {H : Type u} [Group H] {T : Set H}, Group.IsWordHyperbolic H → Good H →
    T.Finite → Subgroup.closure T = ⊤ → ∀ K : Subgroup H, K.IsQuasiconvex T → Good K
  /-- The second property passes to overgroups of finite index. -/
  good_of_finiteIndex : ∀ {H : Type u} [Group H], Group.IsWordHyperbolic H →
    ∀ (L : Subgroup H) [L.FiniteIndex], Good L → Good H
  /-- Some filling below any threshold keeps the first property. -/
  exists_filling_below : ∀ {H : Type u} [Group H] {α : Type u} [MulAction H α]
    [Finite (orbitRel.Quotient H α)], Group.IsWordHyperbolic H → Amb H →
    (∀ T : Set H, T.Finite → Subgroup.closure T = ⊤ →
      ∀ a : α, (stabilizer H a).IsQuasiconvex T) →
    (∀ a b : α, a ≠ b → ((stabilizer H a ⊓ stabilizer H b : Subgroup H) : Set H).Finite) →
    (∀ a : α, Good (stabilizer H a)) →
    ∀ F : α → Subgroup H, IsFillingFamily H F →
      ∃ N : α → Subgroup H, IsFillingFamily H N ∧ (∀ a, N a ≤ F a) ∧
        ∀ (K : Subgroup H) [K.Normal], K = ⨆ a, N a → Group.IsWordHyperbolic (H ⧸ K) →
          Amb (H ⧸ K)
  /-- The second property passes to all deep fillings with the first. -/
  exists_deep : ∀ {H : Type u} [Group H] {α : Type u} [MulAction H α]
    [Finite (orbitRel.Quotient H α)], Group.IsWordHyperbolic H → Amb H → Good H →
    (∀ T : Set H, T.Finite → Subgroup.closure T = ⊤ →
      ∀ a : α, (stabilizer H a).IsQuasiconvex T) →
    (∀ a b : α, a ≠ b → ((stabilizer H a ⊓ stabilizer H b : Subgroup H) : Set H).Finite) →
    ∃ D : α → Subgroup H, IsFillingFamily H D ∧
      ∀ N : α → Subgroup H, IsFillingFamily H N → (∀ a, N a ≤ D a) →
        ∀ (K : Subgroup H) [K.Normal], K = ⨆ a, N a → Group.IsWordHyperbolic (H ⧸ K) →
          Amb (H ⧸ K) → Good (H ⧸ K)

/-- A residually finite group has a normal subgroup of finite index that meets a finite set in
at most the identity. -/
theorem exists_normal_finiteIndex_forall_eq_one {H : Type*} [Group H] [Group.ResiduallyFinite H]
    {E : Set H} (hE : E.Finite) :
    ∃ M : Subgroup H, M.Normal ∧ M.FiniteIndex ∧ ∀ x ∈ E, x ∈ M → x = 1 := by
  classical
  have : Finite E := hE.to_subtype
  choose M hMn hMf hM using fun x : E =>
    show ∃ M : Subgroup H, M.Normal ∧ M.FiniteIndex ∧ ((x : H) ∈ M → (x : H) = 1) by
      by_cases hx : (x : H) = 1
      · exact ⟨⊤, inferInstance, inferInstance, fun _ => hx⟩
      · obtain ⟨M, hM⟩ := Group.exists_finiteIndexNormalSubgroup_notMem (x : H) hx
        exact ⟨M.toSubgroup, M.isNormal', M.isFiniteIndex', fun h => absurd h hM⟩
  exact ⟨⨅ x, M x, normal_iInf_normal hMn, finiteIndex_iInf hMf,
    fun x hx h => hM ⟨x, hx⟩ (mem_iInf.1 h ⟨x, hx⟩)⟩

variable {Amb Good : ∀ (H : Type u) [Group H], Prop} {G : Type u} [Group G] {Ω : Type u}
  [MulAction G Ω] [Finite (orbitRel.Quotient G Ω)] {S : Set G}

/-- **One filling step**: some quotient has finitely many orbits of quasiconvex stabilisers with
the property and smaller intersecting sets, and keeps given elements outside the given products
of stabilisers. -/
theorem exists_filling_step (hGood : IsFillable Amb Good) (hG : Group.IsWordHyperbolic G)
    (hamb : Amb G) (hfin : S.Finite) (hS : Subgroup.closure S = ⊤)
    (hqc : ∀ ω : Ω, (stabilizer G ω).IsQuasiconvex S) (hgood : ∀ ω : Ω, Good (stabilizer G ω))
    {n : ℕ} (hn : ∀ F : Set Ω, (fixingSubgroup G F : Set G).Infinite → F.ncard ≤ n + 1)
    (hinf : ∃ ω : Ω, (stabilizer G ω : Set G).Infinite) (P : Finset (Ω × Ω × G))
    (hP : ∀ p ∈ P, ∀ a ∈ stabilizer G p.1, ∀ b ∈ stabilizer G p.2.1, a * b ≠ p.2.2) :
    ∃ (K : Subgroup G) (_ : K.Normal), Group.IsWordHyperbolic (G ⧸ K) ∧ Amb (G ⧸ K) ∧
      (∀ x : OrbitNode K Ω,
        (stabilizer (G ⧸ K) x).IsQuasiconvex ((QuotientGroup.mk : G → G ⧸ K) '' S)) ∧
      (∀ x : OrbitNode K Ω, Good (stabilizer (G ⧸ K) x)) ∧
      (∀ F : Set (OrbitNode K Ω), (fixingSubgroup (G ⧸ K) F : Set (G ⧸ K)).Infinite →
        F.ncard ≤ n) ∧
      ∀ p ∈ P, ∀ a ∈ stabilizer (G ⧸ K) (orbitNode K p.1),
        ∀ b ∈ stabilizer (G ⧸ K) (orbitNode K p.2.1), a * b ≠ (p.2.2 : G ⧸ K) := by
  classical
  obtain ⟨horb, hqcα, hmal, hafin⟩ := maximalSets_spec hG hfin hS hqc
  obtain ⟨k, hk⟩ := exists_isCentredHyperbolic_mulCayley hG hfin hS
  -- every maximal set has a point, as some stabiliser is infinite
  have hne : ∀ a : maximalSets G Ω, (a : Set Ω).Nonempty := fun a => by
    by_contra hempty
    obtain ⟨ω, hω⟩ := hinf
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hω' : (fixingSubgroup G ({ω} : Set Ω) : Set G).Infinite :=
      hω.mono fun x hx => (mem_fixingSubgroup_iff G).2 fun y hy => by
        rw [Set.mem_singleton_iff.1 hy]; exact hx
    have := a.2.2 {ω} (by simp [hempty]) hω'
    simp [hempty] at this
  have hu : ∀ c : Ω, ∃ u : G, u • (Quotient.mk'' c : orbitRel.Quotient G Ω).out = c := fun c => by
    obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G Ω) c)
    exact ⟨g⁻¹, inv_smul_eq_iff.2 hg.symm⟩
  choose u hu using hu
  -- the thresholds of the filling
  obtain ⟨E₀, hE₀, hdrop⟩ := exists_height_drop hG hfin hS hqc hn
  obtain ⟨F₁, hF₁, hfill⟩ := exists_filling (α := maximalSets G Ω) hG hfin hS hqcα hmal ∅
  choose F₂ hF₂ himage using fun o : orbitRel.Quotient G Ω =>
    exists_filling_quasiconvex_image (α := maximalSets G Ω) hG hfin hS hqcα hmal (hqc o.out)
  choose F₃ hF₃ hsep using fun p : P =>
    exists_separating_filling_mul (α := maximalSets G Ω) hG hfin hS hqcα hmal
      (hqc p.1.1) (hqc p.1.2.1) (hP p.1 p.2)
  set F : Set G := ↑E₀ ∪ ↑F₁ ∪ (⋃ o, ↑(F₂ o)) ∪ ⋃ p, ↑(F₃ p) with hFdef
  have hFfin : F.Finite := ((E₀.finite_toSet.union F₁.finite_toSet).union
    (Set.finite_iUnion fun o => (F₂ o).finite_toSet)).union
      (Set.finite_iUnion fun p => (F₃ p).finite_toSet)
  have hF1 : (1 : G) ∉ F := by simp [hFdef, hE₀, hF₁, hF₂, hF₃]
  -- deep families on the induced cores, avoiding the thresholds
  set E : Set G := ⋃ a ∈ Set.range (orbitRep G : maximalSets G Ω → maximalSets G Ω),
    ⋃ c ∈ (a : Set Ω), (fun x => (u c)⁻¹ * x * u c) '' F with hEdef
  have hEfin : E.Finite :=
    finite_range_orbitRep.biUnion fun a _ => (hafin a).biUnion fun c _ => hFfin.image _
  have hD : ∀ o : orbitRel.Quotient G Ω,
      ∃ D : maximalSetsAt (G := G) o.out → Subgroup (stabilizer G o.out),
        IsFillingFamily (stabilizer G o.out) D ∧
        (∀ b, ∀ x ∈ D b, (x : G) ∈ E → x = 1) ∧
        ∀ N, IsFillingFamily (stabilizer G o.out) N → (∀ b, N b ≤ D b) →
          ∀ (J : Subgroup (stabilizer G o.out)) [J.Normal], J = ⨆ b, N b →
            Group.IsWordHyperbolic (stabilizer G o.out ⧸ J) → Amb (stabilizer G o.out ⧸ J) →
              Good (stabilizer G o.out ⧸ J) := by
    intro o
    obtain ⟨horb', hqc', hmal'⟩ := maximalSetsAt_spec hG hfin hS hqc o.out
    have hhyp := (hqc o.out).isWordHyperbolic hG hS hfin
    obtain ⟨D, hD, hdeep⟩ := hGood.exists_deep hhyp (hGood.amb_subgroup hG hamb hfin hS _
      (hqc o.out)) (hgood o.out) hqc' hmal'
    have := hGood.residuallyFinite hhyp (hgood o.out)
    obtain ⟨M, hMn, hMf, hM⟩ := exists_normal_finiteIndex_forall_eq_one
      (hEfin.preimage (f := ((↑) : stabilizer G o.out → G)) Subtype.val_injective.injOn)
    exact ⟨fun b => D b ⊓ M, hD.inf_normal M, fun b x hx hxE => hM x hxE hx.2,
      fun N hN hle => hdeep N hN fun b => (hle b).trans inf_le_left⟩
  choose D hD havoid hdeep using hD
  -- the stabilisers of the maximal sets have the property too
  have hgoodα : ∀ a : maximalSets G Ω, Good (stabilizer G a) := by
    intro a
    obtain ⟨c, hc⟩ := hne a
    set L := fixingSubgroup G (a : Set Ω)
    have hLc : L ≤ stabilizer G c := fixingSubgroup_le_stabilizer_point hc
    have hLa : L ≤ stabilizer G a := fixingSubgroup_le_stabilizer_maximalSets a
    have hLqc : L.IsQuasiconvex S := fixingSubgroup_isQuasiconvex hS hfin hk hqc (hafin a)
    have hHc := (hqc c).isWordHyperbolic hG hS hfin
    have hL := hLqc.isWordHyperbolic hG hS hfin
    obtain ⟨T, hT, hTg, -⟩ := (hqc c).exists_comparison hS hfin
    have h₁ : Good L := hGood.good_of_mulEquiv
      (Group.IsWordHyperbolic.of_mulEquiv (subgroupOfEquivOfLe hLc).symm hL)
      (hGood.good_subgroup hHc (hgood c) hT hTg _ (hLqc.subgroupOf hG hS hfin (hqc c) hLc hT hTg))
      (subgroupOfEquivOfLe hLc)
    have : (L.subgroupOf (stabilizer G a)).FiniteIndex := ⟨by
      rw [stabilizer_maximalSets]
      exact relIndex_fixingSubgroup_ne_zero (hafin a)⟩
    exact hGood.good_of_finiteIndex ((hqcα a).isWordHyperbolic hG hS hfin) _
      (hGood.good_of_mulEquiv hL h₁ (subgroupOfEquivOfLe hLa).symm)
  -- the filling
  have hF₀ : IsFillingFamily G (coreFamily D) :=
    { le_stabilizer := fun a =>
        (coreFamily_le a).trans (fixingSubgroup_le_stabilizer_maximalSets a)
      conj_mem := fun g a _ hx => coreFamily_conj_mem g a hx
      relIndex_ne_zero := fun a => coreFamily_relIndex_ne_zero hD a (hafin a) }
  obtain ⟨N, hNfill, hNle, hAmb⟩ := hGood.exists_filling_below hG hamb
    (fun T hT hTg a => (hqcα a).of_generators hG hfin hS hT hTg) hmal hgoodα _ hF₀
  have hNfix : ∀ a, N a ≤ fixingSubgroup G (a : Set Ω) := fun a =>
    (hNle a).trans (coreFamily_le a)
  have hNstab := hNfill.le_stabilizer
  have hNconj := hNfill.conj_mem
  have hNidx := hNfill.relIndex_ne_zero
  have hNavoid : ∀ a, ∀ h ∈ F, h ∉ N (orbitRep G a) := fun a h hh hN => by
    obtain ⟨c, hc⟩ := hne (orbitRep G a)
    obtain ⟨y, hy, hye⟩ := (mem_coreFamily_iff.1 (hNle _ hN)).2 (Quotient.mk'' c) (u c) ((hu c).symm ▸ hc)
    simp only [Subgroup.coe_subtype] at hye
    have hy1 : y = 1 := havoid _ _ y hy (hye ▸ Set.mem_iUnion₂.2
      ⟨_, ⟨a, rfl⟩, Set.mem_iUnion₂.2 ⟨c, hc, h, hh, rfl⟩⟩)
    rw [hy1, OneMemClass.coe_one, eq_comm, ← MulAut.conj_symm_apply] at hye
    exact hF1 (((MulAut.conj (u c)).symm.map_eq_one_iff.1 hye) ▸ hh)
  have hcompat : ∀ (ω : Ω) a, ((stabilizer G a ⊓ stabilizer G ω : Subgroup G) : Set G).Infinite →
      N a ≤ stabilizer G ω := fun ω a h =>
    (hNfix a).trans (fixingSubgroup_le_stabilizer_point
      (a.2.mem_of_infinite_inf (hafin a) (stabilizer_maximalSets a ▸ h)))
  set K := ⨆ a, N a with hKdef
  have hKn : K.Normal := normal_iSup_of_conj N hNconj
  obtain ⟨-, -, -, hhyp'⟩ := hfill N hNstab hNconj fun a h hh =>
    hNavoid a h (by simp [hFdef, hh])
  have hQ := hhyp' hNidx K rfl
  have hQamb := hAmb K rfl hQ
  have himage' := fun o => himage o N hNstab hNconj
    (fun a h hh => hNavoid a h (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨o, hh⟩)))) (hcompat o.out)
  set p := QuotientGroup.mk' K
  set S' := (QuotientGroup.mk : G → G ⧸ K) '' S
  have hS' : Subgroup.closure S' = ⊤ := by
    change Subgroup.closure (p '' S) = ⊤
    rw [← MonoidHom.map_closure, hS,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]
  -- the stabilisers of the representatives
  have hrep : ∀ o : orbitRel.Quotient G Ω,
      (stabilizer (G ⧸ K) (orbitNode K o.out)).IsQuasiconvex S' ∧
        Good (stabilizer (G ⧸ K) (orbitNode K o.out)) := by
    intro o
    have hqcimg := (himage' o).2 K rfl hQ
    rw [← stabilizer_orbitNode] at hqcimg
    refine ⟨hqcimg, ?_⟩
    set H := stabilizer G o.out
    set N' : maximalSetsAt (G := G) o.out → Subgroup H := fun b =>
      (N (b : maximalSets G Ω)).subgroupOf H
    have hb : ∀ b : maximalSetsAt (G := G) o.out, N (b : maximalSets G Ω) ≤ H := fun b =>
      (hNfix _).trans (fixingSubgroup_le_stabilizer_point b.2)
    have hN' : IsFillingFamily H N' :=
      { le_stabilizer := fun b => by
          rw [stabilizer_maximalSetsAt]
          exact comap_mono (hNstab b)
        conj_mem := fun g b x hx => by
          exact hNconj (g : G) (b : maximalSets G Ω) (x : G) hx
        relIndex_ne_zero := fun b => by
          rw [stabilizer_maximalSetsAt, ← inf_subgroupOf_right, relIndex_subgroupOf inf_le_right]
          exact mt (relIndex_eq_zero_of_le_right inf_le_left) (hNidx b) }
    set f : H →* G ⧸ K := p.comp H.subtype
    have hker : f.ker = ⨆ b, N' b := by
      apply Subgroup.map_injective H.subtype_injective
      rw [show f.ker = K.subgroupOf H by
          rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']; rfl,
        subgroupOf_map_subtype, inf_comm, (himage' o).1, Subgroup.map_iSup]
      simp only [N', subgroupOf_map_subtype, inf_of_le_left (hb _)]
      refine le_antisymm (iSup₂_le fun a ha => ?_)
        (iSup_le fun b => le_iSup₂_of_le (b : maximalSets G Ω) (hb b) le_rfl)
      -- a group of the core inside the stabiliser is infinite, so the point lies in the set
      have hmem : o.out ∈ (a : Set Ω) := by
        refine a.2.mem_of_infinite_inf (hafin a) (stabilizer_maximalSets a ▸ ?_)
        refine Set.Infinite.mono (fun x hx => ⟨hNstab a hx, ha hx⟩) fun hf => a.2.1 ?_
        exact (finite_of_relIndex_ne_zero (hNidx a) hf).subset
          (fixingSubgroup_le_stabilizer_maximalSets a)
      exact le_iSup_of_le (⟨a, hmem⟩ : maximalSetsAt (G := G) o.out) le_rfl
    have hrange : f.range = stabilizer (G ⧸ K) (orbitNode K o.out) := by
      rw [stabilizer_orbitNode, MonoidHom.range_comp, Subgroup.range_subtype]
    let e : H ⧸ f.ker ≃* stabilizer (G ⧸ K) (orbitNode K o.out) :=
      (QuotientGroup.quotientKerEquivRange f).trans (MulEquiv.subgroupCongr hrange)
    have himg := hqcimg.isWordHyperbolic hQ hS' (hfin.image _)
    have hhypq := Group.IsWordHyperbolic.of_mulEquiv e.symm himg
    exact hGood.good_of_mulEquiv hhypq (hdeep o N' hN'
      (fun b => (comap_mono (hNle _)).trans (coreFamily_subgroupOf_le b)) f.ker hker hhypq
      (hGood.amb_of_mulEquiv himg (hGood.amb_subgroup hQ hQamb (hfin.image _) hS' _ hqcimg)
        e.symm)) e
  -- all other stabilisers are conjugate to those
  have hall : ∀ x : OrbitNode K Ω, (stabilizer (G ⧸ K) x).IsQuasiconvex S' ∧
      Good (stabilizer (G ⧸ K) x) := by
    intro x
    obtain ⟨c, rfl⟩ := orbitNode_surjective x
    obtain ⟨hq, hg⟩ := hrep (Quotient.mk'' c)
    set r := orbitNode K (Quotient.mk'' c : orbitRel.Quotient G Ω).out
    have hx : orbitNode K c = (u c : G ⧸ K) • r := by rw [coe_smul_orbitNode, hu]
    refine ⟨?_, hGood.good_of_mulEquiv (hq.isWordHyperbolic hQ hS' (hfin.image _)) hg
      (stabilizerEquivStabilizer hx)⟩
    obtain ⟨k', hk'⟩ := exists_isCentredHyperbolic_mulCayley hQ (hfin.image _) hS'
    convert hq.smul_conjAct hS' hk' (u c : G ⧸ K) using 1
    rw [hx, stabilizer_smul_eq_stabilizer_map_conj]
    rfl
  refine ⟨K, hKn, hQ, hQamb, fun x => (hall x).1, fun x => (hall x).2, fun T hT =>
    (hdrop N hNfix hNconj hNidx (fun a h hh => hNavoid a h (by simp [hFdef, hh])) K rfl T hT).2,
    fun q hq a ha b hb hab => ?_⟩
  rw [stabilizer_orbitNode] at ha hb
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  refine hsep ⟨q, hq⟩ N hNstab hNconj
    (fun a h hh => hNavoid a h (Or.inr (Set.mem_iUnion.2 ⟨⟨q, hq⟩, hh⟩)))
    (hcompat q.1) (hcompat q.2.1) x hx y hy ?_
  rw [← QuotientGroup.eq_one_iff]
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_mul, ← hab]
  exact inv_mul_cancel _

/-- The induction on the height. -/
theorem exists_normal_finite_image_of_bound (hGood : IsFillable Amb Good) (n : ℕ) :
    ∀ {G : Type u} [Group G] {Ω : Type u} [MulAction G Ω] [Finite (orbitRel.Quotient G Ω)]
      {S : Set G}, Group.IsWordHyperbolic G → Amb G → S.Finite → Subgroup.closure S = ⊤ →
      (∀ ω : Ω, (stabilizer G ω).IsQuasiconvex S) → (∀ ω : Ω, Good (stabilizer G ω)) →
      (∀ F : Set Ω, (fixingSubgroup G F : Set G).Infinite → F.ncard ≤ n) →
      ∀ P : Finset (Ω × Ω × G),
      (∀ p ∈ P, ∀ a ∈ stabilizer G p.1, ∀ b ∈ stabilizer G p.2.1, a * b ≠ p.2.2) →
      ∃ K : Subgroup G, K.Normal ∧ (∀ ω : Ω, K.relIndex (stabilizer G ω) ≠ 0) ∧
        ∀ p ∈ P, ∀ a ∈ stabilizer G p.1, ∀ b ∈ stabilizer G p.2.1, ∀ k ∈ K,
          a * b * k ≠ p.2.2 := by
  induction n with
  | zero =>
    intro G _ Ω _ _ S hG hamb hfin hS hqc hgood hn P hP
    refine ⟨⊥, inferInstance, fun ω => ?_, fun p hp a ha b hb k hk => ?_⟩
    · rw [relIndex_bot_left]
      have : (stabilizer G ω : Set G).Finite := by
        by_contra hinf
        have hω : (fixingSubgroup G ({ω} : Set Ω) : Set G).Infinite :=
          Set.Infinite.mono (fun x hx => (mem_fixingSubgroup_iff G).2 fun y hy => by
            rw [Set.mem_singleton_iff.1 hy]; exact hx) hinf
        simpa using hn _ hω
      have : Finite (stabilizer G ω) := this.to_subtype
      exact Nat.card_pos.ne'
    · rw [mem_bot.1 hk, mul_one]
      exact hP p hp a ha b hb
  | succ n ih =>
    intro G _ Ω _ _ S hG hamb hfin hS hqc hgood hn P hP
    classical
    by_cases hinf : ∃ ω : Ω, (stabilizer G ω : Set G).Infinite
    · obtain ⟨K, hKn, hQ, hamb', hqc', hgood', hn', hP'⟩ :=
        exists_filling_step hGood hG hamb hfin hS hqc hgood hn hinf P hP
      have hS' : Subgroup.closure ((QuotientGroup.mk : G → G ⧸ K) '' S) = ⊤ := by
        change Subgroup.closure (QuotientGroup.mk' K '' S) = ⊤
        rw [← MonoidHom.map_closure, hS,
          Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]
      have := finite_orbits_orbitNode (K := K) (α := Ω)
      obtain ⟨K', hK'n, hidx, hsep⟩ := ih hQ hamb' (hfin.image _) hS' hqc' hgood' hn'
        (P.image fun p => (orbitNode K p.1, orbitNode K p.2.1, (p.2.2 : G ⧸ K))) (by
          simpa only [Finset.forall_mem_image] using hP')
      refine ⟨K'.comap (QuotientGroup.mk' K), hK'n.comap _, fun ω => ?_, fun p hp a ha b hb k hk
        hab => ?_⟩
      · rw [relIndex_comap, ← stabilizer_orbitNode]
        exact hidx _
      · refine hsep _ (Finset.mem_image_of_mem _ hp) _
          (stabilizer_orbitNode (K := K) p.1 ▸ mem_map_of_mem _ ha) _
          (stabilizer_orbitNode (K := K) p.2.1 ▸ mem_map_of_mem _ hb) _ hk ?_
        simp only [QuotientGroup.mk'_apply, ← QuotientGroup.mk_mul, hab]
    · simp only [not_exists, Set.not_infinite] at hinf
      refine ⟨⊥, inferInstance, fun ω => ?_, fun p hp a ha b hb k hk => ?_⟩
      · rw [relIndex_bot_left]
        have : Finite (stabilizer G ω) := (hinf ω).to_subtype
        exact Nat.card_pos.ne'
      · rw [mem_bot.1 hk, mul_one]
        exact hP p hp a ha b hb

/-- **Finite images**: a normal subgroup meets every stabiliser in finite index and keeps finitely
many given elements outside the given products of two stabilisers. -/
theorem exists_normal_finite_image (hGood : IsFillable Amb Good) (hG : Group.IsWordHyperbolic G)
    (hamb : Amb G) (hfin : S.Finite) (hS : Subgroup.closure S = ⊤)
    (hqc : ∀ ω : Ω, (stabilizer G ω).IsQuasiconvex S) (hgood : ∀ ω : Ω, Good (stabilizer G ω))
    (P : Finset (Ω × Ω × G))
    (hP : ∀ p ∈ P, ∀ a ∈ stabilizer G p.1, ∀ b ∈ stabilizer G p.2.1, a * b ≠ p.2.2) :
    ∃ K : Subgroup G, K.Normal ∧ (∀ ω : Ω, K.relIndex (stabilizer G ω) ≠ 0) ∧
      ∀ p ∈ P, ∀ a ∈ stabilizer G p.1, ∀ b ∈ stabilizer G p.2.1, ∀ k ∈ K,
        a * b * k ≠ p.2.2 := by
  obtain ⟨k, hk⟩ := exists_isCentredHyperbolic_mulCayley hG hfin hS
  obtain ⟨n, hn⟩ := exists_ncard_bound hS hfin hk hqc
  exact exists_normal_finite_image_of_bound hGood n hG hamb hfin hS hqc hgood (fun F hF => (hn F hF).2)
    P hP

end DehnFilling
