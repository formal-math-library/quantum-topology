/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.ThomBundles.Complement

/-!
# The product with a representation as the sum of a bundle and a complement

Let an equivariant vector bundle `E` be an orthogonal summand of the product with a representation
`V`.  The product with `V × V` is the sum of two copies of `E` and of two copies of the orthogonal
complement of `E`.

## Main definitions

* `KTheory.EquivariantVectorBundle.Splitting.complement`: two copies of the complement.
* `KTheory.EquivariantVectorBundle.Splitting.Perp`: the orthogonal complement of a fibre.
* `KTheory.EquivariantVectorBundle.Splitting.parts`: the three parts of a pair of vectors.
* `KTheory.EquivariantVectorBundle.Splitting.replace`: the pair with another first part.
-/

noncomputable section

open Bundle Topology

namespace KTheory.EquivariantVectorBundle.Splitting

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] {E : EquivariantVectorBundle G X} (S : E.Splitting)

/-- The projection onto a fibre commutes with the group. -/
theorem retr_eq_zero_smul (g : G) {x : X} {v : S.Space} (h : S.retr x v = 0) :
    S.retr (g • x) (g • v) = 0 :=
  TotalSpace.mk_injective (F := ℝ) (g • x)
    ((S.retr_smul g x v).trans ((congrArg (fun u => g • (⟨x, u⟩ : E.Total)) h).trans
      (E.smul_zeroAt g x)))

/-- The pairs of vectors in the orthogonal complement of a fibre. -/
def complement : SubMulAction G (X × S.Space × S.Space) where
  carrier := {t | S.retr t.1 t.2.1 = 0 ∧ S.retr t.1 t.2.2 = 0}
  smul_mem' g _ h := ⟨S.retr_eq_zero_smul g h.1, S.retr_eq_zero_smul g h.2⟩

/-- The orthogonal complement of a fibre. -/
def Perp (x : X) : Submodule ℝ S.Space :=
  LinearMap.ker (S.retr x)

/-- The stabiliser of a point acts on the orthogonal complement of the fibre. -/
instance (x : X) : MulAction (MulAction.stabilizer G x) (S.Perp x) where
  smul g v := ⟨(g : G) • v.1, by
    have h := S.retr_eq_zero_smul (g : G) v.2
    rwa [g.2] at h⟩
  one_smul v := Subtype.ext (one_smul G v.1)
  mul_smul g h v := Subtype.ext (mul_smul (g : G) (h : G) v.1)

instance (x : X) : ContinuousSMul (MulAction.stabilizer G x) (S.Perp x) :=
  ⟨((continuous_subtype_val.comp continuous_fst).smul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

/-- The part of a vector in the orthogonal complement of a fibre. -/
def rest (x : X) (v : S.Space) : S.Space :=
  v - S.incl x (S.retr x v)

/-- It is orthogonal to the fibre. -/
theorem retr_rest (x : X) (v : S.Space) : S.retr x (S.rest x v) = 0 := by
  rw [rest, map_sub, S.retr_incl, sub_self]

/-- A sum of a vector of the fibre and a vector in the orthogonal complement has the former as its
projection. -/
theorem retr_incl_add {x : X} (e : E.Fibre x) (v : S.Perp x) : S.retr x (S.incl x e + v) = e := by
  rw [map_add, S.retr_incl, show S.retr x v = 0 from v.2, add_zero]

/-- The part in the orthogonal complement is the latter. -/
theorem rest_incl_add {x : X} (e : E.Fibre x) (v : S.Perp x) : S.rest x (S.incl x e + v) = v := by
  rw [rest, S.retr_incl_add, add_sub_cancel_left]

/-- It depends continuously on the vector. -/
theorem continuous_rest : Continuous fun q : X × S.Space => S.rest q.1 q.2 :=
  continuous_snd.sub (S.continuous_incl.comp S.continuous_retr)

/-- The pairs of vectors in the orthogonal complement of one fibre. -/
def perpMap (x : X) (v : S.Perp x × S.Perp x) : S.complement :=
  ⟨(x, v.1, v.2), v.1.2, v.2.2⟩

/-- They are a closed set. -/
theorem isProperMap_perpMap [T2Space X] (x : X) : IsProperMap (S.perpMap x) := by
  have hr : Continuous fun v => (⟨S.rest x v, S.retr_rest x v⟩ : S.Perp x) :=
    (S.continuous_rest.comp (Continuous.prodMk_right x)).subtype_mk _
  have h (v : S.Perp x) : S.rest x v = v := by
    rw [rest, show S.retr x v = 0 from v.2, map_zero, sub_zero]
  refine (Function.LeftInverse.isClosedEmbedding (f := fun t : S.complement =>
    ((⟨S.rest x t.1.2.1, S.retr_rest x _⟩, ⟨S.rest x t.1.2.2, S.retr_rest x _⟩) :
      S.Perp x × S.Perp x)) (fun v => Prod.ext (Subtype.ext (h v.1)) (Subtype.ext (h v.2)))
        ((hr.comp continuous_subtype_val.snd.fst).prodMk (hr.comp continuous_subtype_val.snd.snd))
          ?_).isProperMap
  exact (continuous_const.prodMk ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-- The stabiliser acts on them by its action on the vectors. -/
theorem perpMap_smul (x : X) (g : MulAction.stabilizer G x) (v : S.Perp x × S.Perp x) :
    S.perpMap x (g • v) = (g : G) • S.perpMap x v :=
  Subtype.ext (Prod.ext g.2.symm rfl)

/-- It commutes with the group. -/
theorem rest_smul (g : G) (x : X) (v : S.Space) : S.rest (g • x) (g • v) = g • S.rest x v := by
  obtain ⟨f, hf⟩ := S.exists_linearIsometry g
  have h := (congrArg (fun t : E.Total => S.incl t.1 t.2) (S.retr_smul g x v)).trans
    (S.incl_smul g ⟨x, S.retr x v⟩)
  simp only at h
  rw [rest, rest, h, ← hf, ← hf, ← hf, map_sub]

/-- The three parts of a pair of vectors `(v, w)`: the projection of `v` onto a fibre, that of `w`,
and the parts of both in the orthogonal complement. -/
def parts : EquivariantMap G (X × S.Space × S.Space) (E.Total × E.Total × S.complement) :=
  ⟨⟨fun q => (⟨q.1, S.retr q.1 q.2.1⟩, ⟨q.1, S.retr q.1 q.2.2⟩,
      ⟨(q.1, S.rest q.1 q.2.1, S.rest q.1 q.2.2), S.retr_rest _ _, S.retr_rest _ _⟩),
    (S.continuous_retr.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
      ((S.continuous_retr.comp (continuous_fst.prodMk continuous_snd.snd)).prodMk
        ((continuous_fst.prodMk ((S.continuous_rest.comp
          (continuous_fst.prodMk continuous_snd.fst)).prodMk (S.continuous_rest.comp
            (continuous_fst.prodMk continuous_snd.snd)))).subtype_mk _))⟩,
    fun g q => Prod.ext (S.retr_smul g q.1 q.2.1) (Prod.ext (S.retr_smul g q.1 q.2.2)
      (Subtype.ext (Prod.ext rfl (Prod.ext (S.rest_smul g q.1 q.2.1) (S.rest_smul g q.1 q.2.2)))))⟩

/-- The pair of vectors with given parts. -/
def join (t : E.Total × E.Total × S.complement) : X × S.Space × S.Space :=
  (t.1.1, S.incl t.1.1 t.1.2 + t.2.2.1.2.1, S.incl t.2.1.1 t.2.1.2 + t.2.2.1.2.2)

/-- It is continuous. -/
theorem continuous_join : Continuous S.join :=
  (E.continuous_proj.comp continuous_fst).prodMk (((S.continuous_incl.comp continuous_fst).add
    continuous_snd.snd.subtype_val.snd.fst).prodMk ((S.continuous_incl.comp continuous_snd.fst).add
      continuous_snd.snd.subtype_val.snd.snd))

/-- A pair of vectors is determined by its parts. -/
theorem join_parts (q : X × S.Space × S.Space) : S.join (S.parts.1 q) = q :=
  Prod.ext rfl (Prod.ext (add_sub_cancel _ _) (add_sub_cancel _ _))

/-- It is equivariant. -/
theorem join_smul (g : G) (t : E.Total × E.Total × S.complement) :
    S.join (g • t) = g • S.join t := by
  obtain ⟨f, hf⟩ := S.exists_linearIsometry g
  have h (e : E.Total) (v : S.Space) :
      S.incl (g • e).1 (g • e).2 + g • v = g • (S.incl e.1 e.2 + v) := by
    rw [S.incl_smul, ← hf, ← hf, ← hf, map_add]
  exact Prod.ext (E.proj_smul g t.1) (Prod.ext (h _ _) (h _ _))

/-- The pair of vectors over one point with another projection of the first vector. -/
def replace (t : E.Total × S.Space × S.Space) : X × S.Space × S.Space :=
  S.join (t.1, (S.parts.1 (t.1.1, t.2)).2)

/-- The other parts are those of the given pair. -/
theorem parts_replace (t : E.Total × S.Space × S.Space) :
    S.parts.1 (S.replace t) = (t.1, (S.parts.1 (t.1.1, t.2)).2) := by
  obtain ⟨⟨x, e⟩, v, w⟩ := t
  have h₁ := S.retr_incl_add e ⟨S.rest x v, S.retr_rest x v⟩
  have h₂ := S.rest_incl_add e ⟨S.rest x v, S.retr_rest x v⟩
  have h₃ : S.incl x (S.retr x w) + S.rest x w = w := add_sub_cancel _ _
  refine Prod.ext (congrArg (TotalSpace.mk x) h₁) (Prod.ext ?_ (Subtype.ext ?_))
  · exact congrArg (fun w => (⟨x, S.retr x w⟩ : E.Total)) h₃
  · exact Prod.ext rfl (Prod.ext h₂ (congrArg (S.rest x) h₃))

/-- It depends continuously on the vectors. -/
theorem continuous_replace : Continuous S.replace :=
  S.continuous_join.comp (continuous_fst.prodMk (S.parts.1.continuous.comp
    ((E.continuous_proj.comp continuous_fst).prodMk continuous_snd)).snd)

/-- It commutes with the group. -/
theorem replace_smul (g : G) (t : E.Total × S.Space × S.Space) :
    S.replace (g • t) = g • S.replace t := by
  have h : S.parts.1 ((g • t.1).1, g • t.2) = g • S.parts.1 (t.1.1, t.2) :=
    (congrArg (fun x => S.parts.1 (x, g • t.2)) (E.proj_smul g t.1)).trans
      (S.parts.2 g (t.1.1, t.2))
  exact (congrArg (fun q => S.join (g • t.1, q.2)) h).trans (S.join_smul g (t.1, _))

end KTheory.EquivariantVectorBundle.Splitting

end
