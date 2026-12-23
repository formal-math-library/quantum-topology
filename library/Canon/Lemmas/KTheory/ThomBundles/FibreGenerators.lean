/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.ThomBundles.SplitProduct
import Canon.Lemmas.KTheory.ThomClass.ThomSquare

/-!
# Products of Thom classes on the fibres

Let an equivariant vector bundle `E` be an orthogonal summand of the product with a representation
`V`.  The product with `V × V` is the sum of two copies of `E` and of two copies of the complement.
The product of Thom classes of the three summands restricts on every fibre to a free generator of
the `K`-group of `V × V` over the representation ring of the stabiliser.

## Main results

* `KTheory.IsFreeGenerator.scalarPull`: free generators may be pulled back along homeomorphisms.
* `KTheory.EquivariantVectorBundle.IsThomClass.exists_scalarPull`: a Thom class restricts to the
  Thom classes of spinors of the fibres.
* `KTheory.EquivariantVectorBundle.Splitting.isFreeGenerator_scalarPull`: the product restricts to
  free generators.
-/

noncomputable section

open Bundle Topology FurtherNotions.TwistedDegree

namespace KTheory

open CompactOperatorBundle

/-- The pull-back of a free generator along a homeomorphism is a free generator. -/
theorem IsFreeGenerator.scalarPull {K W W' : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [TopologicalSpace W] [T2Space W] [MulAction K W]
    [ContinuousSMul K W] [TopologicalSpace W'] [MulAction K W'] [ContinuousSMul K W']
    {k : W' → W} (hk : IsHomeomorph k) (hk' : IsProperMap k)
    (hkg : ∀ (g : K) w, k (g • w) = MonoidHom.id K g • k w) {u : ScalarK K W}
    (hu : IsFreeGenerator u) : IsFreeGenerator (scalarPull continuous_id hk' hkg u) := by
  have := hk.isEmbedding.t2Space
  let e : EquivariantMap K W' W := ⟨⟨k, hk.continuous⟩, hkg⟩
  let f := hk.homeomorph
  let e' : EquivariantMap K W W' := ⟨⟨f.symm, f.symm.continuous⟩, fun g w => by
    obtain ⟨w, rfl⟩ := f.surjective w
    exact (congrArg f.symm (hkg g w).symm).trans ((f.symm_apply_apply _).trans
      (congrArg (g • ·) (f.symm_apply_apply w).symm))⟩
  exact .of_scalarPush (e := e) (e' := e') hk.isOpenEmbedding f.symm.isOpenEmbedding
    f.symm_apply_apply ((scalarPush_scalarPull (k := e) hk u).symm ▸ hu)

namespace EquivariantVectorBundle

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  {E : EquivariantVectorBundle G X}

variable (E) in
omit [CompactSpace G] in
/-- A fibre is closed in the total space. -/
theorem isProperMap_mk (x : X) : IsProperMap (TotalSpace.mk x : E.Fibre x → E.Total) :=
  E.isProperMap_fibreMap x

/-- A Thom class restricts to the Thom classes of spinors of the fibres. -/
theorem IsThomClass.exists_scalarPull {u : E.totalK} (hu : E.IsThomClass u) (x : X) :
    ∃ (q : E.Fibre x → ℝ) (T : SpinorModule (MulAction.stabilizer G x) (E.Fibre x) q),
      scalarPull (ψ := (MulAction.stabilizer G x).subtype) continuous_subtype_val
        (E.isProperMap_mk x) E.mk_smul u.1 = T.thomClass := by
  obtain ⟨q, T, hT⟩ := hu x
  refine ⟨q, T, Eq.trans ?_ (congrArg Subtype.val hT)⟩
  exact (k0Map_eq_pullClass (E.isBundleMap_fibreMap x) (E.isProperMap_fibreMap x) u.1).symm

namespace Splitting

variable (S : E.Splitting) (x : X)

/-- The three parts of a pair of vectors over one point. -/
def fibreParts (q : S.Space × S.Space) :
    E.Fibre x × E.Fibre x × S.Perp x × S.Perp x :=
  (S.retr x q.1, S.retr x q.2, ⟨S.rest x q.1, S.retr_rest x _⟩, ⟨S.rest x q.2, S.retr_rest x _⟩)

omit [CompactSpace G] [T2Space X] in
/-- They are the parts of the pair over the point. -/
theorem parts_mk (q : S.Space × S.Space) : S.parts.1 (x, q) =
    Prod.map (TotalSpace.mk x) (Prod.map (TotalSpace.mk x) (S.perpMap x)) (S.fibreParts x q) :=
  rfl

omit [CompactSpace G] in
/-- They are coordinates. -/
theorem isHomeomorph_fibreParts : IsHomeomorph (S.fibreParts x) := by
  have hi : Continuous (S.incl x) := S.continuous_incl.comp (E.isProperMap_mk x).continuous
  have hr : Continuous (S.retr x) :=
    continuous_induced_rng.2 (S.continuous_retr.comp (Continuous.prodMk_right x))
  have hs : Continuous fun v => (⟨S.rest x v, S.retr_rest x v⟩ : S.Perp x) :=
    (continuous_id.sub (hi.comp hr)).subtype_mk _
  exact Homeomorph.isHomeomorph
    { toFun := S.fibreParts x
      invFun := fun t => (S.incl x t.1 + t.2.2.1, S.incl x t.2.1 + t.2.2.2)
      left_inv := fun q => Prod.ext (add_sub_cancel _ _) (add_sub_cancel _ _)
      right_inv := fun t => Prod.ext (S.retr_incl_add t.1 t.2.2.1)
        (Prod.ext (S.retr_incl_add t.2.1 t.2.2.2) (Prod.ext
          (Subtype.ext (S.rest_incl_add t.1 t.2.2.1)) (Subtype.ext (S.rest_incl_add t.2.1 t.2.2.2))))
      continuous_toFun := (hr.comp continuous_fst).prodMk ((hr.comp continuous_snd).prodMk
        ((hs.comp continuous_fst).prodMk (hs.comp continuous_snd)))
      continuous_invFun := ((hi.comp continuous_fst).add
        (continuous_subtype_val.comp continuous_snd.snd.fst)).prodMk
          ((hi.comp continuous_snd.fst).add (continuous_subtype_val.comp continuous_snd.snd.snd)) }

omit [CompactSpace G] [T2Space X] in
/-- The stabiliser acts on the parts. -/
theorem fibreParts_smul (k : MulAction.stabilizer G x) (q : S.Space × S.Space) :
    S.fibreParts x (k • q) = k • S.fibreParts x q := by
  have h (v : S.Space) : S.retr x (k • v) = k • S.retr x v :=
    TotalSpace.mk_injective (F := ℝ) x ((E.mk_smul k _).trans ((S.retr_smul (k : G) x v).symm.trans
      (congrArg (fun y => (⟨y, S.retr y (k • v)⟩ : E.Total)) k.2))).symm
  have h' (v : S.Space) : S.rest x (k • v) = k • S.rest x v :=
    (congrArg (S.rest · (k • v)) k.2).symm.trans (S.rest_smul (k : G) x v)
  exact Prod.ext (h q.1) (Prod.ext (h q.2) (Prod.ext (Subtype.ext (h' q.1)) (Subtype.ext (h' q.2))))

variable {S x}

/-- **Products of Thom classes** restrict to free generators on the fibres. -/
theorem isFreeGenerator_scalarPull {u : E.totalK} (hu : E.IsThomClass u)
    {l : ScalarK G S.complement} {r : S.Perp x × S.Perp x → ℝ}
    {T : SpinorModule (MulAction.stabilizer G x) (S.Perp x × S.Perp x) r}
    (hT : scalarPull (ψ := (MulAction.stabilizer G x).subtype) continuous_subtype_val
      (S.isProperMap_perpMap x) (S.perpMap_smul x) l = T.thomClass)
    {s : ScalarK G (E.Total × S.complement)}
    (hs : (trivialPairing G E.Total S.complement).IsProduct u.1 l s)
    {t : ScalarK G (E.Total × E.Total × S.complement)}
    (ht : (trivialPairing G E.Total (E.Total × S.complement)).IsProduct u.1 s t)
    {v : S.Space × S.Space → E.Total × E.Total × S.complement} (hv : IsProperMap v)
    (hvk : ∀ (k : MulAction.stabilizer G x) q, v (k • q) = (k : G) • v q)
    (h : ∀ q, v q = S.parts.1 (x, q)) :
    IsFreeGenerator (scalarPull (ψ := (MulAction.stabilizer G x).subtype) continuous_subtype_val hv
      hvk t) := by
  obtain ⟨q, T₁, hT₁⟩ := hu.exists_scalarPull x
  have := T₁.isClosedEmbedding_clifford.isEmbedding.t2Space
  have := T.isClosedEmbedding_clifford.isEmbedding.t2Space
  have := T₁.locallyCompactSpace
  have := T.locallyCompactSpace
  have hs' := isProduct_scalarPull (ψ := (MulAction.stabilizer G x).subtype) continuous_subtype_val
    (E.isProperMap_mk x) E.mk_smul (S.isProperMap_perpMap x) (S.perpMap_smul x) hs
  rw [hT₁, hT] at hs'
  have hs'' := hs'.unique (T₁.isProduct_thomClass T)
  have ht' := isProduct_scalarPull (ψ := (MulAction.stabilizer G x).subtype) continuous_subtype_val
    (E.isProperMap_mk x) E.mk_smul ((E.isProperMap_mk x).prodMap (S.isProperMap_perpMap x))
    (fun k q => Prod.ext (E.mk_smul k q.1) (S.perpMap_smul x k q.2)) ht
  rw [hT₁, hs''] at ht'
  have ht'' := ht'.unique (T₁.isProduct_thomClass (T₁.prod T))
  have h₁ := ((T₁.prod (T₁.prod T)).isFreeGenerator_thomClass_of_compact).scalarPull
    (S.isHomeomorph_fibreParts x) (S.isHomeomorph_fibreParts x).isClosedEmbedding.isProperMap
      (S.fibreParts_smul x)
  rw [← ht''] at h₁
  have e := scalarPull_scalarPull (ψ := (MulAction.stabilizer G x).subtype) continuous_subtype_val
    ((E.isProperMap_mk x).prodMap ((E.isProperMap_mk x).prodMap (S.isProperMap_perpMap x)))
    (fun k q => Prod.ext (E.mk_smul k q.1) (Prod.ext (E.mk_smul k q.2.1) (S.perpMap_smul x k q.2.2)))
    (χ := MonoidHom.id _) continuous_id (S.isHomeomorph_fibreParts x).isClosedEmbedding.isProperMap
      (S.fibreParts_smul x) (ω := (MulAction.stabilizer G x).subtype) continuous_subtype_val hv hvk
        (fun _ => rfl) (fun q => (h q).trans (S.parts_mk x q)) t
  rw [← e]
  exact h₁

end Splitting

end EquivariantVectorBundle

end KTheory

end
