import Canon.Lemmas.CobordismSingularities.Structured.LinkValues
import Mathlib.LinearAlgebra.LinearPMap

/-!
# The values of the links at a point are linear
-/

open Bundle HigherBord Set Function

namespace CobordismSingularities

variable {n k : ℕ}

/-- The values of a link at a point are linear in the vector, the radial component and the vector at
the label. -/
theorem StructuredSingularityDatum.smul_add_mem_link (X : StructuredSingularityDatum n k)
    {i : Fin k} {j : Fin ((i : ℕ) + 1)} {a : (X.bundle i.succ).Base} {e u u' : ℕ → ℝ} {b b' : ℝ}
    {v v' : (X.bundle i.succ).Fiber a}
    {c : (X.bundle (j.castLE (Nat.succ_le_succ i.isLt.le))).Base}
    {z z' : (X.bundle (j.castLE (Nat.succ_le_succ i.isLt.le))).Fiber c}
    (h : (((e, u), (b, (⟨a, v⟩ : (X.bundle i.succ).Total))), ⟨c, z⟩) ∈ X.link i j)
    (h' : (((e, u'), (b', (⟨a, v'⟩ : (X.bundle i.succ).Total))), ⟨c, z'⟩) ∈ X.link i j) (s t : ℝ) :
    (((e, s • u + t • u'), (s * b + t * b', (⟨a, s • v + t • v'⟩ : (X.bundle i.succ).Total))),
      ⟨c, s • z + t • z'⟩) ∈ X.link i j := by
  obtain ⟨⟨a, B⟩, rfl⟩ := (X.bundle i.succ).exists_frame a
  obtain ⟨t₀, hh, ht₀⟩ := exists_mem_boxFamily_linkIntervals n i
  have hB : ∀ w, B.repr.symm (B.repr w) = w := B.repr.symm_apply_apply
  have hmem : ∀ (u : ℕ → ℝ) b (v : (X.bundle i.succ).Fiber a)
      (z : (X.bundle (j.castLE (Nat.succ_le_succ i.isLt.le))).Total),
      ((((e, (t₀, ExtSimplex.vertex 0)), (u, linkDirection n i b (B.repr v))), z) :
        (X.toStructuredShape.truncate i i.isLt.le).Graph j 0) ∈
          X.toStructuredShape.frameCylinder i ⟨a, B⟩ j ↔
        (((e, u), (b, (⟨a, v⟩ : (X.bundle i.succ).Total))), z) ∈ X.link i j := by
    intro u b v z
    rw [X.mem_frameCylinder_iff i j ⟨a, B⟩ (ht₀ _) hh (e, u) b (B.repr v) z]
    exact iff_of_eq (congrArg (fun v => (((e, u), (b, (⟨a, v⟩ : (X.bundle i.succ).Total))), z) ∈
      X.link i j) (hB v))
  obtain ⟨r, σ, -, hσ⟩ := (X.isLink i ⟨a, B⟩).1 j
  obtain ⟨F, -, hlin, hG⟩ := (hσ 0).2.2
  have h1 := (hmem u b v _).2 h
  have h2 := (hmem u' b' v' _).2 h'
  rw [show X.toStructuredShape.frameCylinder i ⟨a, B⟩ j = _ from hG] at h1 h2
  obtain ⟨q, hq⟩ := h1
  obtain ⟨q', hq'⟩ := h2
  have hx : q'.1.1 = q.1.1 := Total.toInf_injective
    ((congrArg (fun z => z.1.1) hq').trans (congrArg (fun z => z.1.1) hq).symm)
  obtain ⟨c₀, L, hL⟩ := hlin q.1.1 q.2.1.1 q.2.2
  have hL' : ∀ x y, L (s • x + t • y) = s • L x + t • L y := fun x y => by
    rw [map_add, map_smul, map_smul]
  have hm : q'.1.2 ∈ verticalSpace (σ 0).M q.1.1 := hx ▸ q'.2.1.2
  have e1 : (⟨c, z⟩ : (X.bundle (j.castLE (Nat.succ_le_succ i.isLt.le))).Total) =
      ⟨c₀, L ⟨q.1.2, q.2.1.2⟩⟩ := (congrArg Prod.snd hq).symm.trans (hL q rfl)
  have e2 : (⟨c, z'⟩ : (X.bundle (j.castLE (Nat.succ_le_succ i.isLt.le))).Total) =
      ⟨c₀, L ⟨q'.1.2, hm⟩⟩ := (congrArg Prod.snd hq').symm.trans (hL q' hx)
  obtain rfl : c = c₀ := congrArg (fun z => z.proj) e1
  obtain rfl := TotalSpace.mk_inj.1 e1
  obtain rfl := TotalSpace.mk_inj.1 e2
  let q'' : cornerBundle (σ 0).M (i - (j : ℕ)) :=
    ⟨(q.1.1, s • q.1.2 + t • q'.1.2), ⟨⟨q.2.1.1, Submodule.add_mem _
      (Submodule.smul_mem _ _ q.2.1.2) (Submodule.smul_mem _ _ hm)⟩, q.2.2⟩⟩
  refine (hmem _ _ _ _).1 ?_
  rw [show X.toStructuredShape.frameCylinder i ⟨a, B⟩ j = _ from hG]
  refine ⟨q'', Prod.ext (Prod.ext (congrArg (fun z => z.1.1) hq :) (Prod.ext ?_ ?_)) ?_⟩
  · have e3 : extendZero r q.1.2.1 = u := congrArg (fun z => z.1.2.1) hq
    have e4 : extendZero r q'.1.2.1 = u' := congrArg (fun z => z.1.2.1) hq'
    show extendZero r (s • q.1.2.1 + t • q'.1.2.1) = s • u + t • u'
    rw [← e3, ← e4]
    funext p
    unfold extendZero
    by_cases hp : p < r <;> simp [hp]
  · have e3 : q.1.2.2 = linkDirection n i b (B.repr v) := congrArg (fun z => z.1.2.2) hq
    have e4 : q'.1.2.2 = linkDirection n i b' (B.repr v') := congrArg (fun z => z.1.2.2) hq'
    show s • q.1.2.2 + t • q'.1.2.2 =
      linkDirection n i (s * b + t * b') (B.repr (s • v + t • v'))
    have e5 : B.repr (s • v + t • v') = s • B.repr v + t • B.repr v' :=
      (B.repr.map_add _ _).trans (congrArg₂ _ (B.repr.map_smul _ _) (B.repr.map_smul _ _))
    rw [e3, e4, e5]
    funext d
    simp only [linkDirection, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  · refine (hL q'' rfl).trans (congrArg (TotalSpace.mk c) ?_)
    exact hL' ⟨q.1.2, q.2.1.2⟩ ⟨q'.1.2, hm⟩

/-- A relation between vector spaces that is closed under linear combinations and has one value at
`0` is contained in the graph of a linear map. -/
theorem exists_linearMap_of_relation {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B]
    [Module ℝ B] {R : Set (A × B)} (hR : ∀ p ∈ R, ∀ q ∈ R, ∀ s t : ℝ, s • p + t • q ∈ R)
    (h0 : ∀ b, ((0 : A), b) ∈ R → b = 0) : ∃ L : A →ₗ[ℝ] B, ∀ p ∈ R, p.2 = L p.1 := by
  rcases R.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact ⟨0, by simp⟩
  let P : Submodule ℝ (A × B) :=
    { carrier := R
      add_mem' := fun {p q} hp hq => by simpa using hR p hp q hq 1 1
      zero_mem' := by simpa using hR p₀ hp₀ p₀ hp₀ 0 0
      smul_mem' := fun c p hp => by simpa using hR p hp p hp c 0 }
  have hP : ∀ p ∈ P, p.1 = 0 → p.2 = 0 := fun p hp h => h0 _ (by rwa [← h])
  obtain ⟨L, hL⟩ := P.toLinearPMap.toFun.exists_extend
  refine ⟨L, fun p hp => ?_⟩
  have h1 : p ∈ P.toLinearPMap.graph := by
    rw [Submodule.toLinearPMap_graph_eq P hP]
    exact hp
  obtain ⟨y, h2, h3⟩ := (LinearPMap.mem_graph_iff _).1 h1
  rw [← h2, ← h3]
  exact (LinearMap.congr_fun hL y).symm

end CobordismSingularities
