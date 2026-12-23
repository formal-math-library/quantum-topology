/-
Filling families on the malnormal core that come from the stabilisers of points.
-/
import Canon.Lemmas.GroupTheory.DehnFilling.HeightDrop

/-!
# Families on the core induced by the point stabilisers

For each point the maximal intersecting sets through it form a family on which its stabiliser
acts: the induced core. Equivariant families of subgroups of finite index on the induced cores of
the representatives of the orbits extend to the whole core: a set takes the intersection of the
conjugates of the groups that its points carry.

## Main definitions

* `DehnFilling.IsFillingFamily`: equivariant subgroups of finite index of the stabilisers.
* `DehnFilling.maximalSetsAt`: the induced core.
* `DehnFilling.coreFamily`: the extended family.

## Main results

* `DehnFilling.maximalSetsAt_spec`: the induced core is almost malnormal, quasiconvex, cofinite.
* `DehnFilling.coreFamily_le`, `DehnFilling.coreFamily_conj_mem`,
  `DehnFilling.coreFamily_relIndex_ne_zero`: the extension is an equivariant family of finite
  index in the common stabilisers.
-/

open MulAction Pointwise Subgroup
open SimpleGraph (mulCayley connected_mulCayley)

namespace DehnFilling

/-- An equivariant family of subgroups of finite index of the stabilisers. -/
structure IsFillingFamily (G : Type*) [Group G] {α : Type*} [MulAction G α]
    (N : α → Subgroup G) : Prop where
  /-- The subgroup of a point fixes it. -/
  le_stabilizer : ∀ a, N a ≤ stabilizer G a
  /-- The family is equivariant. -/
  conj_mem : ∀ (g : G) a, ∀ x ∈ N a, g * x * g⁻¹ ∈ N (g • a)
  /-- The subgroups have finite index in the stabilisers. -/
  relIndex_ne_zero : ∀ a, (N a).relIndex (stabilizer G a) ≠ 0

variable {G Ω : Type*} [Group G] [MulAction G Ω] {S : Set G}

/-- Intersecting a filling family with a normal subgroup of finite index gives one. -/
theorem IsFillingFamily.inf_normal {α : Type*} [MulAction G α] {N : α → Subgroup G}
    (hN : IsFillingFamily G N) (H : Subgroup G) [hH : H.Normal] [hfi : H.FiniteIndex] :
    IsFillingFamily G fun a => N a ⊓ H where
  le_stabilizer a := inf_le_left.trans (hN.le_stabilizer a)
  conj_mem g a x hx := ⟨hN.conj_mem g a x hx.1, hH.conj_mem x hx.2 g⟩
  relIndex_ne_zero a :=
    relIndex_inf_ne_zero (hN.relIndex_ne_zero a) fun h => hfi.index_ne_zero <|
      relIndex_top_right H ▸ relIndex_eq_zero_of_le_right le_top h

/-- The maximal intersecting sets through a point, with the action of its stabiliser. -/
def maximalSetsAt (r : Ω) : SubMulAction (stabilizer G r) (maximalSets G Ω) where
  carrier := {a | r ∈ (a : Set Ω)}
  smul_mem' h _ ha := ⟨r, ha, mem_stabilizer_iff.1 h.2⟩

/-- The stabiliser of a point of the induced core is cut out by its stabiliser. -/
theorem stabilizer_maximalSetsAt {r : Ω} (b : maximalSetsAt (G := G) r) :
    stabilizer (stabilizer G r) b =
      (stabilizer G (b : maximalSets G Ω)).subgroupOf (stabilizer G r) := by
  ext h
  simp [mem_stabilizer_iff, Subtype.ext_iff, Subgroup.mem_subgroupOf, Subgroup.smul_def]

/-- The induced core is an almost malnormal family of quasiconvex subgroups of the stabiliser
with finitely many orbits. -/
theorem maximalSetsAt_spec [Finite (orbitRel.Quotient G Ω)] (hG : Group.IsWordHyperbolic G)
    (hfin : S.Finite) (hS : Subgroup.closure S = ⊤)
    (hqc : ∀ ω : Ω, (stabilizer G ω).IsQuasiconvex S) (r : Ω) :
    Finite (orbitRel.Quotient (stabilizer G r) (maximalSetsAt (G := G) r)) ∧
      (∀ (T : Set (stabilizer G r)), T.Finite → Subgroup.closure T = ⊤ →
        ∀ b : maximalSetsAt (G := G) r, (stabilizer (stabilizer G r) b).IsQuasiconvex T) ∧
      (∀ b c : maximalSetsAt (G := G) r, b ≠ c → ((stabilizer (stabilizer G r) b ⊓
        stabilizer (stabilizer G r) c : Subgroup (stabilizer G r)) :
          Set (stabilizer G r)).Finite) := by
  classical
  obtain ⟨horb, hqcα, hmal, hafin⟩ := maximalSets_spec hG hfin hS hqc
  obtain ⟨k, hk⟩ := exists_isCentredHyperbolic_mulCayley hG hfin hS
  refine ⟨?_, fun T hT hTg b => ?_, fun b c hbc => ?_⟩
  · -- one translate of each representative for each of its points in the orbit of `r`
    let ι := Σ o : orbitRel.Quotient G (maximalSets G Ω),
      {c : Ω // c ∈ ((o.out : maximalSets G Ω) : Set Ω) ∧ c ∈ orbit G r}
    have : ∀ o : orbitRel.Quotient G (maximalSets G Ω),
        Finite {c : Ω // c ∈ ((o.out : maximalSets G Ω) : Set Ω) ∧ c ∈ orbit G r} := fun o =>
      ((hafin o.out).subset fun c hc => hc.1 :
        {c : Ω | c ∈ ((o.out : maximalSets G Ω) : Set Ω) ∧ c ∈ orbit G r}.Finite).to_subtype
    choose u hu using fun i : ι => mem_orbit_iff.1 i.2.2.2
    refine Finite.of_surjective (fun i : ι => (Quotient.mk'' (⟨(u i)⁻¹ • i.1.out,
      ⟨i.2.1, i.2.2.1, inv_smul_eq_iff.2 (hu i).symm⟩⟩ : maximalSetsAt (G := G) r) :
        orbitRel.Quotient (stabilizer G r) (maximalSetsAt (G := G) r))) fun ρ => ?_
    induction ρ using Quotient.inductionOn' with
    | h b =>
      obtain ⟨x, hx⟩ := orbitRel_apply.1
        (Quotient.mk_out (s := orbitRel G (maximalSets G Ω)) (b : maximalSets G Ω))
      have hxb : x • (b : maximalSets G Ω) =
          (Quotient.mk'' (b : maximalSets G Ω) : orbitRel.Quotient G (maximalSets G Ω)).out := hx
      set i : ι := ⟨Quotient.mk'' (b : maximalSets G Ω), x • r, hxb ▸ ⟨r, b.2, rfl⟩,
        mem_orbit r x⟩ with hi
      refine ⟨i, Quotient.sound' (orbitRel_apply.2 ⟨⟨(u i)⁻¹ * x, ?_⟩, ?_⟩)⟩
      · rw [mem_stabilizer_iff, mul_smul]
        exact inv_smul_eq_iff.2 (hu i).symm
      · refine Subtype.ext ?_
        change ((u i)⁻¹ * x) • (b : maximalSets G Ω) = _
        rw [mul_smul, hxb]
  · rw [stabilizer_maximalSetsAt, ← Subgroup.inf_subgroupOf_right]
    exact ((hqcα b).inf hS hfin hk (hqc r)).subgroupOf hG hS hfin (hqc r) inf_le_right hT hTg
  · rw [stabilizer_maximalSetsAt, stabilizer_maximalSetsAt]
    exact ((hmal b c fun h => hbc (Subtype.ext h)).preimage Subtype.val_injective.injOn).subset
      fun x hx => ⟨Subgroup.mem_subgroupOf.1 hx.1, Subgroup.mem_subgroupOf.1 hx.2⟩

/-- The translate of a member of the core that brings one of its points to `r`. -/
def pointAt {r : Ω} (a : maximalSets G Ω) (g : G) (hg : g • r ∈ (a : Set Ω)) :
    maximalSetsAt (G := G) r :=
  ⟨g⁻¹ • a, ⟨g • r, hg, inv_smul_smul g r⟩⟩

variable {D : ∀ o : orbitRel.Quotient G Ω,
  maximalSetsAt (G := G) o.out → Subgroup (stabilizer G o.out)}

/-- The extension of families on the induced cores to the whole core. -/
noncomputable def coreFamily (D : ∀ o : orbitRel.Quotient G Ω,
    maximalSetsAt (G := G) o.out → Subgroup (stabilizer G o.out))
    (a : maximalSets G Ω) : Subgroup G :=
  fixingSubgroup G (a : Set Ω) ⊓ ⨅ (o : orbitRel.Quotient G Ω) (g : G)
    (hg : g • o.out ∈ (a : Set Ω)),
    ((D o (pointAt a g hg)).map (stabilizer G o.out).subtype).comap
      (MulAut.conj g⁻¹).toMonoidHom

/-- Membership in the extended family. -/
theorem mem_coreFamily_iff {a : maximalSets G Ω} {x : G} :
    x ∈ coreFamily D a ↔ x ∈ fixingSubgroup G (a : Set Ω) ∧
      ∀ (o : orbitRel.Quotient G Ω) (g : G) (hg : g • o.out ∈ (a : Set Ω)),
        g⁻¹ * x * g ∈ (D o (pointAt a g hg)).map (stabilizer G o.out).subtype := by
  simp [coreFamily, Subgroup.mem_iInf]

/-- The extended family fixes the points of its sets. -/
theorem coreFamily_le (a : maximalSets G Ω) :
    coreFamily D a ≤ fixingSubgroup G (a : Set Ω) :=
  inf_le_left

/-- The extended family is equivariant. -/
theorem coreFamily_conj_mem (y : G) (a : maximalSets G Ω) {x : G}
    (hx : x ∈ coreFamily D a) : y * x * y⁻¹ ∈ coreFamily D (y • a) := by
  rw [mem_coreFamily_iff] at hx ⊢
  refine ⟨(mem_fixingSubgroup_smul_iff y _ _).2 (by simpa [mul_assoc] using hx.1),
    fun o g hg => ?_⟩
  have hg' : (y⁻¹ * g) • o.out ∈ (a : Set Ω) := by
    obtain ⟨c, hc, hce⟩ := hg
    rwa [mul_smul, ← hce, inv_smul_smul]
  have he : pointAt (y • a) g hg = pointAt a (y⁻¹ * g) hg' :=
    Subtype.ext (show g⁻¹ • y • a = (y⁻¹ * g)⁻¹ • a by
      rw [mul_inv_rev, inv_inv, mul_smul])
  rw [he]
  simpa [mul_assoc] using hx.2 o _ hg'

/-- On the induced cores the extension lies inside the families. -/
theorem coreFamily_subgroupOf_le {o : orbitRel.Quotient G Ω}
    (b : maximalSetsAt (G := G) o.out) :
    (coreFamily D (b : maximalSets G Ω)).subgroupOf (stabilizer G o.out) ≤ D o b := fun x hx => by
  have h := (mem_coreFamily_iff.1 (Subgroup.mem_subgroupOf.1 hx)).2 o 1
    ((one_smul G o.out).symm ▸ b.2)
  have he : pointAt (b : maximalSets G Ω) 1 ((one_smul G o.out).symm ▸ b.2) = b :=
    Subtype.ext (by simp [pointAt])
  rw [he] at h
  simpa using h

/-- The extension of families of finite index has finite index. -/
theorem coreFamily_relIndex_ne_zero (hD : ∀ o, IsFillingFamily (stabilizer G o.out) (D o))
    (a : maximalSets G Ω) (hfin : (a : Set Ω).Finite) :
    (coreFamily D a).relIndex (stabilizer G a) ≠ 0 := by
  have : Finite (a : Set Ω) := hfin.to_subtype
  set J := fixingSubgroup G (a : Set Ω)
  let ι := {i : orbitRel.Quotient G Ω × (a : Set Ω) // ∃ u : G, u • i.1.out = (i.2 : Ω)}
  have : Finite ι := Finite.of_injective (fun i => i.1.2) fun i j (h : i.1.2 = j.1.2) => by
    refine Subtype.ext (Prod.ext ?_ h)
    obtain ⟨v, hv⟩ := i.2
    obtain ⟨w, hw⟩ := j.2
    rw [← Quotient.out_eq' i.1.1, ← Quotient.out_eq' j.1.1]
    exact Quotient.sound' (orbitRel_apply.2 ⟨v⁻¹ * w, by
      change (v⁻¹ * w) • j.1.1.out = _
      rw [mul_smul, hw, ← h, ← hv, inv_smul_smul]⟩)
  -- one element carrying the representative to each point
  choose u hu using fun i : ι => i.2
  let f : ι → Subgroup G := fun i =>
    ((D i.1.1 (pointAt a (u i) ((hu i).symm ▸ i.1.2.2))).map
      (stabilizer G i.1.1.out).subtype).comap (MulAut.conj (u i)⁻¹).toMonoidHom
  have hle : J ⊓ ⨅ i, f i ≤ coreFamily D a := by
    intro x hx
    refine mem_coreFamily_iff.2 ⟨hx.1, fun o g hg => ?_⟩
    set i : ι := ⟨(o, ⟨g • o.out, hg⟩), g, rfl⟩
    have hxc : (u i)⁻¹ * x * u i ∈
        (D o (pointAt a (u i) ((hu i).symm ▸ hg))).map (stabilizer G o.out).subtype := by
      simpa [f, i] using Subgroup.mem_iInf.1 hx.2 i
    obtain ⟨y, hy, hyx⟩ := hxc
    have hh : g⁻¹ * u i ∈ stabilizer G o.out := by
      rw [mem_stabilizer_iff, mul_smul, show u i • o.out = g • o.out from hu i, inv_smul_smul]
    set h : stabilizer G o.out := ⟨g⁻¹ * u i, hh⟩
    have he : pointAt a g hg = h • pointAt a (u i) ((hu i).symm ▸ hg) :=
      Subtype.ext (show g⁻¹ • a = (g⁻¹ * u i) • (u i)⁻¹ • a by
        rw [smul_smul, mul_inv_cancel_right])
    rw [he]
    refine ⟨h * y * h⁻¹, (hD o).conj_mem h _ y hy, ?_⟩
    simp only [Subgroup.coe_subtype] at hyx ⊢
    rw [Subgroup.coe_mul, Subgroup.coe_mul, hyx, InvMemClass.coe_inv]
    simp [h, mul_assoc]
  have hJ : J.relIndex (stabilizer G a) ≠ 0 := by
    rw [stabilizer_maximalSets]
    exact Subgroup.relIndex_fixingSubgroup_ne_zero hfin
  have hf : ∀ i, (f i).relIndex J ≠ 0 := fun i => by
    simp only [f, Subgroup.relIndex_comap]
    set b := pointAt a (u i) ((hu i).symm ▸ i.1.2.2)
    refine mt (Subgroup.relIndex_eq_zero_of_le_right ?_)
      (show ((D i.1.1 b).map (stabilizer G i.1.1.out).subtype).relIndex
          ((stabilizer (stabilizer G i.1.1.out) b).map (stabilizer G i.1.1.out).subtype) ≠ 0 by
        rw [Subgroup.relIndex_map_map_of_injective _ _ (stabilizer G i.1.1.out).subtype_injective]
        exact (hD i.1.1).relIndex_ne_zero b)
    rintro _ ⟨x, hx, rfl⟩
    have hxr : (u i)⁻¹ * x * u i ∈ stabilizer G i.1.1.out := by
      rw [mem_stabilizer_iff, mul_smul, mul_smul, hu, (mem_fixingSubgroup_iff G).1 hx _ i.1.2.2,
        inv_smul_eq_iff, hu]
    refine ⟨⟨_, hxr⟩, ?_, by simp⟩
    rw [SetLike.mem_coe, stabilizer_maximalSetsAt, Subgroup.mem_subgroupOf, mem_stabilizer_iff]
    change ((u i)⁻¹ * x * u i) • ((u i)⁻¹ • a) = (u i)⁻¹ • a
    rw [smul_smul, mul_inv_cancel_right, mul_smul,
      mem_stabilizer_iff.1 (fixingSubgroup_le_stabilizer_maximalSets a hx)]
  refine mt (Subgroup.relIndex_eq_zero_of_le_left hle) ?_
  rw [← Subgroup.inf_relIndex_right]
  have h1 : (J ⊓ ⨅ i, f i).relIndex J ≠ 0 := by
    rw [inf_comm, Subgroup.inf_relIndex_right]
    exact Subgroup.relIndex_iInf_ne_zero hf
  exact Subgroup.relIndex_inf_ne_zero (Subgroup.relIndex_ne_zero_trans h1 hJ)
    (fun h => one_ne_zero ((Subgroup.relIndex_eq_one.2 le_rfl).symm.trans h))

end DehnFilling
