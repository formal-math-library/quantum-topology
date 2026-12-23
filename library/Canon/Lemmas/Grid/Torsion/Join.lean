/-
The maps of a saddle that joins two components, on collapsed homology.
-/
import Canon.Lemmas.Grid.Torsion.CollapseBasic
import Canon.Lemmas.Grid.Torsion.OSwitch
import Canon.Lemmas.Grid.Torsion.OneX

/-!
# The maps of a join

Let `G'` arise from `S` by exchanging the `O`s of two columns `j` and `j'` of different
components, and let `P` be the columns of the component of `j'` in `S`.  On `G'` the two columns
lie on one component and the count `f` of the rectangles with one `X` in `P` is a homotopy
between their variables.  So the homology of `G'` with both columns marked is
`i H ⊕ f i H` for the homology `H` with the marks of `G'` and the map `i` forgetting the mark:
the second coordinate is the Bockstein of the new mark.  Composed with the maps of the exchange
of the `O`s it gives the maps `F` and `E` of the join.

## Main results

* `Grid.Diagram.exists_decomposition_insertMark`: the splitting of the homology with one mark
  more.
* `Grid.Diagram.exists_joinMaps`: `F E = 0`, `F f E = v` and `E F f + f E F = v`, both maps
  commuting with the variable and with the counts of one `X` of the other components.
* `Grid.Diagram.IsOSwitch.exists_joinMaps`: the same for a switch of the `O`s of two components.
-/

open MonomialGenerators

namespace Grid

namespace Diagram

variable {n n' l l' : ℕ}

/-- A cycle of the collapsed complex is a chain whose differential is a relation. -/
theorem collapsedBoundary_mk_eq_zero {G : Diagram n} {m : Fin (l + 1) → Fin n} {z : Gens n} :
    G.collapsedBoundary m (Submodule.Quotient.mk z) = 0 ↔
      G.countOp (ZMod 2) ∅ 0 z ∈ collapseRel m :=
  Submodule.Quotient.mk_eq_zero _

/-- A class of the collapsed homology vanishes if and only if its chain is a boundary up to the
relations. -/
theorem collapsedClass_eq_zero_iff {G : Diagram n} {m : Fin (l + 1) → Fin n} {z : Gens n}
    (hz : G.collapsedBoundary m (Submodule.Quotient.mk z) = 0) :
    (Submodule.Quotient.mk ⟨Submodule.Quotient.mk z, hz⟩ : G.collapsedHomology m) = 0 ↔
      ∃ w, z + G.countOp (ZMod 2) ∅ 0 w ∈ collapseRel m := by
  refine (Submodule.Quotient.mk_eq_zero _).trans
    ⟨fun ⟨y, hy⟩ => ?_, fun ⟨w, hw⟩ => ⟨Submodule.Quotient.mk w, ?_⟩⟩
  · induction y using Submodule.Quotient.induction_on with
    | _ w =>
      have h : G.countOp (ZMod 2) ∅ 0 w - z ∈ collapseRel m := (Submodule.Quotient.eq _).1 hy
      refine ⟨w, ?_⟩
      rwa [ZModModule.sub_eq_add, add_comm] at h
  · refine (Submodule.Quotient.eq _).2 ?_
    rwa [ZModModule.sub_eq_add, add_comm]

/-- The variable of every marked column induces the common variable. -/
theorem isInduced_mulVar_mark (G : Diagram n) (m : Fin (l + 1) → Fin n) (t : Fin (l + 1)) :
    IsInduced G m G m (mulVar (ZMod 2) (Equiv.Perm (Fin n)) (m t)) (G.collapsedVar m) := by
  intro z hz
  obtain ⟨hz₀, h₀⟩ := G.isInduced_collapsedVar m z hz
  have he : (Submodule.Quotient.mk (mulVar (ZMod 2) (Equiv.Perm (Fin n)) (m 0) z) :
      Gens n ⧸ collapseRel m) =
        Submodule.Quotient.mk (mulVar (ZMod 2) (Equiv.Perm (Fin n)) (m t) z) := by
    rw [Submodule.Quotient.eq, ZModModule.sub_eq_add]
    exact mulVar_add_mulVar_mem_collapseRel m 0 t z
  refine ⟨by rw [← he]; exact hz₀, ?_⟩
  rw [h₀]
  simp only [he]

/-- The identity induces the map that forgets relations. -/
theorem exists_isInduced_id_of_le (G : Diagram n) {m' : Fin (l' + 1) → Fin n}
    {m : Fin (l + 1) → Fin n} (h : collapseRel m' ≤ collapseRel m) :
    ∃ i, IsInduced G m' G m LinearMap.id i :=
  (G.existsUnique_isInduced m' G m LinearMap.id h fun z => by simp).exists

/-- The count with one `X` over a set closed under following the link, in the diagram with the
`O`s of a column inside and one outside exchanged, is a homotopy between the two variables. -/
theorem countOp_comp_oneXOp_add_of_swap {S G' : Diagram n} {j j' : Fin n} (hX : G'.X = S.X)
    (hO : G'.O = S.O * Equiv.swap j j') {P : Finset (Fin n)}
    (hP : ∀ c, c ∈ P ↔ S.next c ∈ P) (hjP : j ∉ P) (hj'P : j' ∈ P) (z : Gens n) :
    G'.countOp (ZMod 2) ∅ 0 (G'.oneXOp P z) + G'.oneXOp P (G'.countOp (ZMod 2) ∅ 0 z) =
      mulVar (ZMod 2) (Equiv.Perm (Fin n)) j z + mulVar (ZMod 2) (Equiv.Perm (Fin n)) j' z := by
  have hsum : G'.countOp (ZMod 2) ∅ 0 (G'.oneXOp P z) +
      G'.oneXOp P (G'.countOp (ZMod 2) ∅ 0 z) =
        ∑ c ∈ P, (mulVar (ZMod 2) (Equiv.Perm (Fin n)) (G'.O.symm (G'.X c)) z +
          mulVar (ZMod 2) (Equiv.Perm (Fin n)) c z) := by
    simp only [oneXOp, LinearMap.sum_apply, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h := LinearMap.congr_fun (G'.countOp_homotopy (k := ZMod 2) ∅ c) z
    simpa [blockedMulVar] using h
  have hperm : ∑ c ∈ P, mulVar (ZMod 2) (Equiv.Perm (Fin n)) (G'.O.symm (G'.X c)) z =
      ∑ c ∈ P, mulVar (ZMod 2) (Equiv.Perm (Fin n)) (Equiv.swap j j' c) z := by
    refine Finset.sum_equiv S.next.symm (fun c => ?_) fun c _ => congrArg
      (fun a => mulVar (ZMod 2) (Equiv.Perm (Fin n)) a z) ?_
    · simpa using (hP (S.next.symm c)).symm
    · rw [hX, hO, Equiv.symm_apply_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_self]
      simp [next, Equiv.Perm.mul_def, Equiv.Perm.inv_def]
  rw [hsum, Finset.sum_add_distrib, hperm, ← Finset.sum_add_distrib,
    Finset.sum_eq_single j' (fun c hc hne => ?_) fun h => absurd hj'P h,
    Equiv.swap_apply_right]
  rw [Equiv.swap_apply_of_ne_of_ne (fun h : c = j => hjP (h ▸ hc)) hne]
  exact ZModModule.add_self _

/-- Moving two summands across an equality, in characteristic two. -/
theorem add_eq_of_add_eq_zmodTwo {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] {a b c d e : M}
    (h : a + (b + c) = d + e) : b + e = a + c + d := by
  have he : e = d + (a + (b + c)) := by rw [h, ← add_assoc, ZModModule.add_self, zero_add]
  rw [he, show b + (d + (a + (b + c))) = (b + b) + (a + c + d) by abel, ZModModule.add_self,
    zero_add]

/-- Moving one summand across an equality and cancelling a second, in characteristic two. -/
theorem add_eq_of_add_eq_zmodTwo' {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {a b c r u e : M} (h : a + b + c = r + u) : a + (u + e + c) = r + (b + e) := by
  rw [show a + (u + e + c) = a + b + c + (u + e + b) + 0 - (b + b) by abel, h,
    ZModModule.add_self b, show r + u + (u + e + b) + 0 - 0 = u + u + (r + (b + e)) by abel,
    ZModModule.add_self u, zero_add]

section Splitting

variable {G' : Diagram n} {m : Fin (l + 1 + 1) → Fin n} {m' : Fin (l + 1) → Fin n}
  {f₀ U : Gens n →ₗ[ZMod 2] Gens n}
  {i : G'.collapsedHomology m' →ₗ[ZMod 2] G'.collapsedHomology m}
  {f : Module.End (ZMod 2) (G'.collapsedHomology m)}

/-- If `f₀` is a homotopy between zero and `U` and the differential of `z` is `U y` up to the
relations of `m'`, modulo which `U` is injective, then `y` is a cycle for `m'` and the class of
`z` for `m` is the sum of a forgotten class and of `f` of the forgotten class of `y`. -/
theorem exists_eq_add_of_homotopy
    (hdf : ∀ z, G'.countOp (ZMod 2) ∅ 0 (f₀ z) = U z + f₀ (G'.countOp (ZMod 2) ∅ 0 z))
    (hUd : ∀ z, G'.countOp (ZMod 2) ∅ 0 (U z) = U (G'.countOp (ZMod 2) ∅ 0 z))
    (hcancel : ∀ z, U z ∈ collapseRel m' → z ∈ collapseRel m')
    (hfR : ∀ r ∈ collapseRel m', f₀ r ∈ collapseRel m')
    (hi : IsInduced G' m' G' m LinearMap.id i) (hf : IsInduced G' m G' m f₀ f) {z y : Gens n}
    (hz : G'.collapsedBoundary m (Submodule.Quotient.mk z) = 0)
    (h : G'.countOp (ZMod 2) ∅ 0 z + U y ∈ collapseRel m') :
    ∃ (hy : G'.collapsedBoundary m' (Submodule.Quotient.mk y) = 0) (p : G'.collapsedHomology m'),
      Submodule.Quotient.mk ⟨Submodule.Quotient.mk z, hz⟩ =
        i p + f (i (Submodule.Quotient.mk ⟨Submodule.Quotient.mk y, hy⟩)) := by
  have hdy : G'.countOp (ZMod 2) ∅ 0 y ∈ collapseRel m' := by
    refine hcancel _ ?_
    have h1 := Submodule.mem_comap.1 (G'.collapseRel_le_comap_countOp m' 0 h)
    rwa [map_add, ← LinearMap.comp_apply, countOp_zero_comp_self, LinearMap.zero_apply, zero_add,
      hUd] at h1
  have hz' : G'.countOp (ZMod 2) ∅ 0 (z + f₀ y) ∈ collapseRel m' := by
    rw [map_add, hdf, ← add_assoc]
    exact add_mem h (hfR _ hdy)
  obtain ⟨_, hia⟩ := hi _ (collapsedBoundary_mk_eq_zero.2 hz')
  obtain ⟨hy₁, hib⟩ := hi _ (collapsedBoundary_mk_eq_zero.2 hdy)
  obtain ⟨_, hfb⟩ := hf _ hy₁
  refine ⟨collapsedBoundary_mk_eq_zero.2 hdy,
    Submodule.Quotient.mk ⟨_, collapsedBoundary_mk_eq_zero.2 hz'⟩, ?_⟩
  rw [hia, hib]
  simp only [LinearMap.id_apply] at hfb ⊢
  rw [hfb, ← Submodule.Quotient.mk_add]
  refine congrArg _ (Subtype.ext ?_)
  show Submodule.Quotient.mk z =
    Submodule.Quotient.mk (z + f₀ y) + Submodule.Quotient.mk (f₀ y)
  rw [← Submodule.Quotient.mk_add, add_assoc, ZModModule.add_self, add_zero]

/-- If `f₀` is a homotopy between zero and `U` and the relations of `m` are those of `m'` and
the image of `U`, modulo which `U` is injective, then the homology for `m` is generated by the
images of that for `m'` under the forgetful map and its composite with `f`. -/
theorem surjective_coprod_of_homotopy
    (hdf : ∀ z, G'.countOp (ZMod 2) ∅ 0 (f₀ z) = U z + f₀ (G'.countOp (ZMod 2) ∅ 0 z))
    (hUd : ∀ z, G'.countOp (ZMod 2) ∅ 0 (U z) = U (G'.countOp (ZMod 2) ∅ 0 z))
    (hsplit : ∀ r ∈ collapseRel m, ∃ r' ∈ collapseRel m', ∃ y, r = r' + U y)
    (hcancel : ∀ z, U z ∈ collapseRel m' → z ∈ collapseRel m')
    (hfR : ∀ r ∈ collapseRel m', f₀ r ∈ collapseRel m')
    (hi : IsInduced G' m' G' m LinearMap.id i) (hf : IsInduced G' m G' m f₀ f) :
    Function.Surjective (LinearMap.coprod i (f ∘ₗ i)) := by
  intro x
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    obtain ⟨x, hx⟩ := x
    induction x using Submodule.Quotient.induction_on with
    | _ z =>
      obtain ⟨r', hr', y, hy⟩ := hsplit _ (collapsedBoundary_mk_eq_zero.1 hx)
      obtain ⟨hy', p, hp⟩ := exists_eq_add_of_homotopy hdf hUd hcancel hfR hi hf (y := y) hx
        (by rwa [hy, add_assoc, ZModModule.add_self, add_zero])
      exact ⟨(p, Submodule.Quotient.mk ⟨_, hy'⟩), hp.symm⟩

/-- Under the hypotheses of `surjective_coprod_of_homotopy` the two images are independent. -/
theorem injective_coprod_of_homotopy
    (hdf : ∀ z, G'.countOp (ZMod 2) ∅ 0 (f₀ z) = U z + f₀ (G'.countOp (ZMod 2) ∅ 0 z))
    (hUd : ∀ z, G'.countOp (ZMod 2) ∅ 0 (U z) = U (G'.countOp (ZMod 2) ∅ 0 z))
    (hsplit : ∀ r ∈ collapseRel m, ∃ r' ∈ collapseRel m', ∃ y, r = r' + U y)
    (hcancel : ∀ z, U z ∈ collapseRel m' → z ∈ collapseRel m')
    (hfR : ∀ r ∈ collapseRel m', f₀ r ∈ collapseRel m')
    (hi : IsInduced G' m' G' m LinearMap.id i) (hf : IsInduced G' m G' m f₀ f) :
    Function.Injective (LinearMap.coprod i (f ∘ₗ i)) := by
  have hdd : ∀ z, G'.countOp (ZMod 2) ∅ 0 (G'.countOp (ZMod 2) ∅ 0 z) = 0 := fun z =>
    LinearMap.congr_fun (G'.countOp_zero_comp_self (k := ZMod 2) ∅) z
  have hdR : ∀ r ∈ collapseRel m', G'.countOp (ZMod 2) ∅ 0 r ∈ collapseRel m' := fun r hr =>
    Submodule.mem_comap.1 (G'.collapseRel_le_comap_countOp m' 0 hr)
  refine (injective_iff_map_eq_zero _).2 ?_
  rintro ⟨x, y⟩ h
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    obtain ⟨x, hx⟩ := x
    induction x using Submodule.Quotient.induction_on with
    | _ za =>
      induction y using Submodule.Quotient.induction_on with
      | _ y =>
        obtain ⟨y, hy⟩ := y
        induction y using Submodule.Quotient.induction_on with
        | _ zb =>
          obtain ⟨ha₁, hia⟩ := hi za hx
          obtain ⟨hb₁, hib⟩ := hi zb hy
          obtain ⟨hb₂, hfb⟩ := hf _ hb₁
          rw [LinearMap.coprod_apply, LinearMap.comp_apply, hia, hib, hfb,
            ← Submodule.Quotient.mk_add] at h
          simp only [LinearMap.id_apply] at h
          have hsum : G'.collapsedBoundary m (Submodule.Quotient.mk (za + f₀ zb)) = 0 := by
            rw [Submodule.Quotient.mk_add, map_add]
            simp only [LinearMap.id_apply] at ha₁ hb₂
            rw [ha₁, hb₂, add_zero]
          obtain ⟨w, hw⟩ := (collapsedClass_eq_zero_iff hsum).1 h
          obtain ⟨r, hr, s, hs⟩ := hsplit _ hw
          have hza := collapsedBoundary_mk_eq_zero.1 hx
          have hzb := collapsedBoundary_mk_eq_zero.1 hy
          have hUb : zb + G'.countOp (ZMod 2) ∅ 0 s ∈ collapseRel m' := by
            refine hcancel _ ?_
            have h1 :
                G'.countOp (ZMod 2) ∅ 0 za + (U zb + f₀ (G'.countOp (ZMod 2) ∅ 0 zb)) =
                  G'.countOp (ZMod 2) ∅ 0 r + U (G'.countOp (ZMod 2) ∅ 0 s) := by
              have h := congrArg (G'.countOp (ZMod 2) ∅ 0) hs
              rwa [map_add, map_add, map_add, hdd, add_zero, hdf, hUd] at h
            have h2 : U (zb + G'.countOp (ZMod 2) ∅ 0 s) = G'.countOp (ZMod 2) ∅ 0 za +
                f₀ (G'.countOp (ZMod 2) ∅ 0 zb) + G'.countOp (ZMod 2) ∅ 0 r := by
              rw [map_add]
              exact add_eq_of_add_eq_zmodTwo h1
            rw [h2]
            exact add_mem (add_mem hza (hfR _ hzb)) (hdR _ hr)
          refine Prod.ext ((collapsedClass_eq_zero_iff hx).2 ⟨f₀ s + w, ?_⟩)
            ((collapsedClass_eq_zero_iff hy).2 ⟨s, hUb⟩)
          have h4 : za + G'.countOp (ZMod 2) ∅ 0 (f₀ s + w) =
              r + f₀ (zb + G'.countOp (ZMod 2) ∅ 0 s) := by
            rw [map_add, hdf, map_add]
            exact add_eq_of_add_eq_zmodTwo' hs
          rw [h4]
          exact add_mem hr (hfR _ hUb)

/-- Under the same hypotheses the square of `f` maps into the first image. -/
theorem exists_apply_apply_eq_of_homotopy
    (hdf : ∀ z, G'.countOp (ZMod 2) ∅ 0 (f₀ z) = U z + f₀ (G'.countOp (ZMod 2) ∅ 0 z))
    (hUf : ∀ z, f₀ (U z) = U (f₀ z))
    (hfR : ∀ r ∈ collapseRel m', f₀ r ∈ collapseRel m')
    (hi : IsInduced G' m' G' m LinearMap.id i) (hf : IsInduced G' m G' m f₀ f)
    (x : G'.collapsedHomology m') : ∃ a, f (f (i x)) = i a := by
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    obtain ⟨x, hx⟩ := x
    induction x using Submodule.Quotient.induction_on with
    | _ z =>
      have hz := collapsedBoundary_mk_eq_zero.1 hx
      have hff : G'.countOp (ZMod 2) ∅ 0 (f₀ (f₀ z)) ∈ collapseRel m' := by
        rw [hdf, hdf, map_add, hUf, ← add_assoc, ZModModule.add_self, zero_add]
        exact hfR _ (hfR _ hz)
      obtain ⟨h₁, hia⟩ := hi z hx
      obtain ⟨h₂, hfa⟩ := hf _ h₁
      obtain ⟨_, hffa⟩ := hf _ h₂
      obtain ⟨_, hiff⟩ := hi _ (collapsedBoundary_mk_eq_zero.2 hff)
      refine ⟨Submodule.Quotient.mk ⟨_, collapsedBoundary_mk_eq_zero.2 hff⟩, ?_⟩
      rw [hia, hfa, hffa, hiff]
      rfl

end Splitting

/-- A relation of the marks with one column `j'` more is a relation of the old marks and a
multiple of the sum of the variable of `j'` and that of a mark. -/
theorem exists_add_of_mem_collapseRel_insert {j j' : Fin n} {m : Fin (l + 1 + 1) → Fin n}
    {m' : Fin (l + 1) → Fin n} (hm : Set.range m = insert j' (Set.range m'))
    (hj : j ∈ Set.range m') {r : Gens n} (hr : r ∈ collapseRel m) :
    ∃ r' ∈ collapseRel m', ∃ y, r = r' + (mulVar (ZMod 2) (Equiv.Perm (Fin n)) j +
      mulVar (ZMod 2) (Equiv.Perm (Fin n)) j') y := by
  obtain ⟨a₀, ha₀⟩ := hj
  have hR₂ : collapseRel m = collapseRel (Fin.snoc m' j' : Fin (l + 1 + 1) → Fin n) := by
    refine collapseRel_eq_of_range_eq ?_
    rw [hm, Fin.range_snoc]
  rw [hR₂, collapseRel_eq_sup_last, Fin.snoc_comp_castSucc, Submodule.mem_sup] at hr
  obtain ⟨r', hr', _, ⟨y, rfl⟩, rfl⟩ := hr
  refine ⟨r' + (mulVar (ZMod 2) _ (m' a₀) y + mulVar (ZMod 2) _ (m' 0) y),
    add_mem hr' (mulVar_add_mulVar_mem_collapseRel m' a₀ 0 y), y, ?_⟩
  rw [← Fin.castSucc_zero, Fin.snoc_castSucc, Fin.snoc_last, LinearMap.add_apply,
    LinearMap.add_apply, ha₀]
  rw [add_assoc, add_left_cancel_iff, add_add_add_comm, ZModModule.add_self, zero_add,
    add_comm]

/-- **One mark more.**  If the marks `m` are those of `m'` and a further column `j'`, and `P` is
as in `countOp_comp_oneXOp_add_of_swap` with `j` marked, then the count with one `X` in `P`
induces a map `f` of the homology with the marks `m`, which is the direct sum of the images of
the homology with the marks `m'` under the forgetful map `i` and under `f ∘ i`; `f ∘ f` maps
into the first. -/
theorem exists_decomposition_insertMark {S G' : Diagram n} {j j' : Fin n} (hX : G'.X = S.X)
    (hO : G'.O = S.O * Equiv.swap j j') {P : Finset (Fin n)}
    (hP : ∀ c, c ∈ P ↔ S.next c ∈ P) (hjP : j ∉ P) (hj'P : j' ∈ P)
    {m : Fin (l + 1 + 1) → Fin n} {m' : Fin (l + 1) → Fin n}
    (hm : Set.range m = insert j' (Set.range m')) (hj : j ∈ Set.range m')
    (hj' : j' ∉ Set.range m') :
    ∃ (i : G'.collapsedHomology m' →ₗ[ZMod 2] G'.collapsedHomology m)
      (f : Module.End (ZMod 2) (G'.collapsedHomology m))
      (e : (G'.collapsedHomology m' × G'.collapsedHomology m') ≃ₗ[ZMod 2]
        G'.collapsedHomology m),
      IsInduced G' m' G' m LinearMap.id i ∧ IsInduced G' m G' m (G'.oneXOp P) f ∧
      (∀ p, e p = i p.1 + f (i p.2)) ∧
      (∀ y, ∃ a, f (f (i y)) = i a) ∧
      ∀ (z : Gens n) (hz : G'.collapsedBoundary m (Submodule.Quotient.mk z) = 0) (y : Gens n),
        G'.countOp (ZMod 2) ∅ 0 z + (mulVar (ZMod 2) (Equiv.Perm (Fin n)) j +
            mulVar (ZMod 2) (Equiv.Perm (Fin n)) j') y ∈ collapseRel m' →
          ∃ (hy : G'.collapsedBoundary m' (Submodule.Quotient.mk y) = 0) (p : _),
            Submodule.Quotient.mk ⟨Submodule.Quotient.mk z, hz⟩ =
              i p + f (i (Submodule.Quotient.mk ⟨Submodule.Quotient.mk y, hy⟩)) := by
  obtain ⟨a₀, ha₀⟩ := hj
  let U : Gens n →ₗ[ZMod 2] Gens n :=
    mulVar (ZMod 2) (Equiv.Perm (Fin n)) j + mulVar (ZMod 2) (Equiv.Perm (Fin n)) j'
  have hdf : ∀ z, G'.countOp (ZMod 2) ∅ 0 (G'.oneXOp P z) +
      G'.oneXOp P (G'.countOp (ZMod 2) ∅ 0 z) = U z := fun z =>
    countOp_comp_oneXOp_add_of_swap hX hO hP hjP hj'P z
  have hdf' : ∀ z, G'.countOp (ZMod 2) ∅ 0 (G'.oneXOp P z) =
      U z + G'.oneXOp P (G'.countOp (ZMod 2) ∅ 0 z) := fun z => by
    rw [← hdf, add_assoc, ZModModule.add_self, add_zero]
  have hUd : ∀ z, G'.countOp (ZMod 2) ∅ 0 (U z) = U (G'.countOp (ZMod 2) ∅ 0 z) := fun z => by
    have h1 := LinearMap.congr_fun (G'.mulVar_comp_countOp (k := ZMod 2) ∅ 0 j) z
    have h2 := LinearMap.congr_fun (G'.mulVar_comp_countOp (k := ZMod 2) ∅ 0 j') z
    simp only [LinearMap.comp_apply] at h1 h2
    simp only [U, LinearMap.add_apply, map_add, h1, h2]
  have hUf : ∀ z, G'.oneXOp P (U z) = U (G'.oneXOp P z) := fun z => by
    have h1 := LinearMap.congr_fun (G'.oneXOp_comp_mulVar P j) z
    have h2 := LinearMap.congr_fun (G'.oneXOp_comp_mulVar P j') z
    simp only [LinearMap.comp_apply] at h1 h2
    simp only [U, LinearMap.add_apply, map_add, h1, h2]
  have hle : collapseRel m' ≤ collapseRel m := by
    refine iSup_le fun t => ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨a, ha⟩ : m' t ∈ Set.range m := hm ▸ Set.mem_insert_of_mem _ ⟨t, rfl⟩
    obtain ⟨b, hb⟩ : m' 0 ∈ Set.range m := hm ▸ Set.mem_insert_of_mem _ ⟨0, rfl⟩
    rw [LinearMap.add_apply, ← ha, ← hb]
    exact mulVar_add_mulVar_mem_collapseRel m a b z
  have hUR : ∀ z, U z ∈ collapseRel m := fun z => by
    obtain ⟨a, ha⟩ : j ∈ Set.range m := hm ▸ Set.mem_insert_of_mem _ ⟨a₀, ha₀⟩
    obtain ⟨b, hb⟩ : j' ∈ Set.range m := hm ▸ Set.mem_insert _ _
    rw [LinearMap.add_apply, ← ha, ← hb]
    exact mulVar_add_mulVar_mem_collapseRel m a b z
  have hsplit : ∀ r ∈ collapseRel m, ∃ r' ∈ collapseRel m', ∃ y, r = r' + U y := fun r hr =>
    exists_add_of_mem_collapseRel_insert hm ⟨a₀, ha₀⟩ hr
  have hcancel : ∀ z, U z ∈ collapseRel m' → z ∈ collapseRel m' := fun z hz => by
    refine mem_collapseRel_of_mulVar_add_mem (fun t ht => hj' ⟨t, ht⟩) a₀ ?_
    rwa [ha₀, add_comm]
  have hfR : ∀ r ∈ collapseRel m', G'.oneXOp P r ∈ collapseRel m' := fun r hr =>
    Submodule.mem_comap.1 (G'.collapseRel_le_comap_oneXOp m' P hr)
  obtain ⟨i, hi⟩ := G'.exists_isInduced_id_of_le hle
  obtain ⟨f, hf⟩ := (G'.existsUnique_isInduced m G' m (G'.oneXOp P)
    (G'.collapseRel_le_comap_oneXOp m P)
    fun z => by
      rw [ZModModule.sub_eq_add, add_comm (G'.oneXOp P _), hdf]
      exact hUR z).exists
  exact ⟨i, f, LinearEquiv.ofBijective (LinearMap.coprod i (f ∘ₗ i))
      ⟨injective_coprod_of_homotopy hdf' hUd hsplit hcancel hfR hi hf,
        surjective_coprod_of_homotopy hdf' hUd hsplit hcancel hfR hi hf⟩,
    hi, hf, fun _ => rfl, exists_apply_apply_eq_of_homotopy hdf' hUf hfR hi hf,
    fun _ hz _ h => exists_eq_add_of_homotopy hdf' hUd hcancel hfR hi hf hz h⟩

/-- The algebra of a join: from the splitting `A = i B ⊕ f i B` and maps `σ : A → C` and
`μ : C → A` whose composites are the variables, the maps `F = snd ∘ μ` and `E = σ ∘ i`. -/
theorem exists_joinMaps_of_decomposition {A B C : Type*} [AddCommGroup A] [Module (ZMod 2) A]
    [AddCommGroup B] [Module (ZMod 2) B] [AddCommGroup C] [Module (ZMod 2) C]
    (i : B →ₗ[ZMod 2] A) (f : Module.End (ZMod 2) A) (e : (B × B) ≃ₗ[ZMod 2] A)
    (he : ∀ p, e p = i p.1 + f (i p.2)) (hff : ∀ y, ∃ a, f (f (i y)) = i a)
    (σ : A →ₗ[ZMod 2] C) (μ : C →ₗ[ZMod 2] A) (vA : Module.End (ZMod 2) A)
    (vB : Module.End (ZMod 2) B) (vC : Module.End (ZMod 2) C) (hvi : vA ∘ₗ i = i ∘ₗ vB)
    (hvf : vA ∘ₗ f = f ∘ₗ vA) (hσμ : σ ∘ₗ μ = vC) (hμσ : μ ∘ₗ σ = vA) :
    ∃ (F : C →ₗ[ZMod 2] B) (E : B →ₗ[ZMod 2] C),
      E = σ ∘ₗ i ∧ (∀ c p q, μ c = i p + f (i q) → F c = q) ∧
      F ∘ₗ vC = vB ∘ₗ F ∧ E ∘ₗ vB = vC ∘ₗ E ∧ F ∘ₗ E = 0 ∧
      (∀ g : Module.End (ZMod 2) C, μ ∘ₗ g = f ∘ₗ μ → σ ∘ₗ f = g ∘ₗ σ →
        F ∘ₗ g ∘ₗ E = vB ∧ E ∘ₗ F ∘ₗ g + g ∘ₗ E ∘ₗ F = vC) ∧
      ∀ (gA : Module.End (ZMod 2) A) (gB : Module.End (ZMod 2) B) (gC : Module.End (ZMod 2) C),
        gA ∘ₗ i = i ∘ₗ gB → gA ∘ₗ f = f ∘ₗ gA → μ ∘ₗ gC = gA ∘ₗ μ → σ ∘ₗ gA = gC ∘ₗ σ →
          F ∘ₗ gC = gB ∘ₗ F ∧ E ∘ₗ gB = gC ∘ₗ E := by
  let β : A →ₗ[ZMod 2] B := LinearMap.snd (ZMod 2) B B ∘ₗ e.symm.toLinearMap
  have hβi : ∀ x, β (i x) = 0 := fun x => by
    rw [show i x = e (x, 0) by simp [he]]
    simp [β]
  have hβf : ∀ x, β (f (i x)) = x := fun x => by
    rw [show f (i x) = e (0, x) by simp [he]]
    simp [β]
  have hnat : ∀ (g : Module.End (ZMod 2) A) (g' : Module.End (ZMod 2) B),
      g ∘ₗ i = i ∘ₗ g' → g ∘ₗ f = f ∘ₗ g → ∀ z, β (g z) = g' (β z) := by
    intro g g' h1 h2 z
    obtain ⟨⟨p, q⟩, rfl⟩ := e.surjective z
    have h1' := fun x => LinearMap.congr_fun h1 x
    have h2' := LinearMap.congr_fun h2 (i q)
    simp only [LinearMap.comp_apply] at h1' h2'
    rw [he, map_add, map_add, map_add, h1', h2', h1', hβi, hβf, hβi, hβf, zero_add, zero_add]
  have hvβ := hnat vA vB hvi hvf
  have hvi' := fun x => LinearMap.congr_fun hvi x
  have hσμ' := fun x => LinearMap.congr_fun hσμ x
  have hμσ' := fun x => LinearMap.congr_fun hμσ x
  simp only [LinearMap.comp_apply] at hvi' hσμ' hμσ'
  refine ⟨β ∘ₗ μ, σ ∘ₗ i, rfl, fun c p q h => ?_, ?_, ?_, ?_, fun g hg₁ hg₂ => ⟨?_, ?_⟩,
    fun gA gB gC h1 h2 h3 h4 => ⟨?_, ?_⟩⟩
  · rw [LinearMap.comp_apply, h, map_add, hβi, hβf, zero_add]
  · exact LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, ← hσμ', hμσ', hvβ]
  · exact LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, ← hvi', ← hσμ', hμσ']
  · exact LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, hμσ', hvi', hβi]
  · refine LinearMap.ext fun x => ?_
    have h := LinearMap.congr_fun hg₁ (σ (i x))
    simp only [LinearMap.comp_apply] at h ⊢
    rw [h, hμσ', hvi', hβf]
  · refine LinearMap.ext fun x => ?_
    have h := LinearMap.congr_fun hg₁ x
    have h' := fun y => LinearMap.congr_fun hg₂ y
    simp only [LinearMap.comp_apply] at h h'
    simp only [LinearMap.add_apply, LinearMap.comp_apply]
    rw [h, ← h', ← map_add σ, ← hσμ']
    obtain ⟨⟨p, q⟩, hz⟩ := e.surjective (μ x)
    obtain ⟨a, ha⟩ := hff q
    simp [← hz, he, ha, hβi, hβf]
  · refine LinearMap.ext fun x => ?_
    have h := LinearMap.congr_fun h3 x
    simp only [LinearMap.comp_apply] at h ⊢
    rw [h, hnat gA gB h1 h2]
  · refine LinearMap.ext fun x => ?_
    have h := LinearMap.congr_fun h4 (i x)
    have h' := LinearMap.congr_fun h1 x
    simp only [LinearMap.comp_apply] at h h' ⊢
    rw [← h, h']

/-- An induced map whose chain map intertwines all counts by the multiplicities at the `X`s up
to the relations intertwines the operators with one `X`. -/
theorem IsInduced.comp_oneXOp {A : Diagram n} {B : Diagram n'} {m : Fin (l + 1) → Fin n}
    {m' : Fin (l' + 1) → Fin n'} {φ : Gens n →ₗ[ZMod 2] Gens n'}
    {Φ : A.collapsedHomology m →ₗ[ZMod 2] B.collapsedHomology m'} (hΦ : IsInduced A m B m' φ Φ)
    {D : Finset (Fin n)} {D' : Finset (Fin n')}
    (hφ : ∀ z, φ (A.oneXOp D z) - B.oneXOp D' (φ z) ∈ collapseRel m')
    {fA : Module.End (ZMod 2) (A.collapsedHomology m)}
    {fB : Module.End (ZMod 2) (B.collapsedHomology m')}
    (hA : IsInduced A m A m (A.oneXOp D) fA) (hB : IsInduced B m' B m' (B.oneXOp D') fB) :
    Φ ∘ₗ fA = fB ∘ₗ Φ :=
  (hΦ.comp hA).eq_of_homotopic (hB.comp hΦ) (H := 0) (by simp) fun z => by simpa using hφ z

/-- The count with one `X` in a set of columns is intertwined if every count by the
multiplicities at the `X`s is. -/
theorem oneXOp_mem_of_forall_countOp {A B : Diagram n} {m : Fin (l + 1) → Fin n}
    (φ : Gens n →ₗ[ZMod 2] Gens n)
    (hφ : ∀ v z, φ (A.countOp (ZMod 2) ∅ v z) - B.countOp (ZMod 2) ∅ v (φ z) ∈ collapseRel m)
    (D : Finset (Fin n)) (z : Gens n) :
    φ (A.oneXOp D z) - B.oneXOp D (φ z) ∈ collapseRel m := by
  simp only [oneXOp, LinearMap.sum_apply, map_sum, ← Finset.sum_sub_distrib]
  exact sum_mem fun c _ => hφ _ z

/-- A composite congruent to a marked variable induces the common variable. -/
theorem IsInduced.comp_eq_collapsedVar {A B : Diagram n} {m : Fin (l + 1) → Fin n}
    {φ ψ : Gens n →ₗ[ZMod 2] Gens n} {Φ : A.collapsedHomology m →ₗ[ZMod 2] B.collapsedHomology m}
    {Ψ : B.collapsedHomology m →ₗ[ZMod 2] A.collapsedHomology m} (hΨ : IsInduced B m A m ψ Ψ)
    (hΦ : IsInduced A m B m φ Φ) (t : Fin (l + 1))
    (h : ∀ z, ψ (φ z) - mulVar (ZMod 2) (Equiv.Perm (Fin n)) (m t) z ∈ collapseRel m) :
    Ψ ∘ₗ Φ = A.collapsedVar m :=
  (hΨ.comp hΦ).eq_of_homotopic (A.isInduced_mulVar_mark m t) (H := 0) (by simp)
    fun z => by simpa using h z

/-- Two maps that intertwine the differentials up to the relations and whose composites are a
marked variable induce maps of the homologies whose composites are the common variable. -/
theorem exists_switchMaps_collapsed {A B : Diagram n} {m : Fin (l + 1) → Fin n}
    (σ μ : Gens n →ₗ[ZMod 2] Gens n)
    (hσU : ∀ t, σ ∘ₗ mulVar (ZMod 2) (Equiv.Perm (Fin n)) (m t) =
      mulVar (ZMod 2) (Equiv.Perm (Fin n)) (m t) ∘ₗ σ)
    (hμU : ∀ t, μ ∘ₗ mulVar (ZMod 2) (Equiv.Perm (Fin n)) (m t) =
      mulVar (ZMod 2) (Equiv.Perm (Fin n)) (m t) ∘ₗ μ)
    (hσd : ∀ v z, σ (B.countOp (ZMod 2) ∅ v z) - A.countOp (ZMod 2) ∅ v (σ z) ∈ collapseRel m)
    (hμd : ∀ v z, μ (A.countOp (ZMod 2) ∅ v z) - B.countOp (ZMod 2) ∅ v (μ z) ∈ collapseRel m)
    (a : Fin (l + 1))
    (hσμ : ∀ z, σ (μ z) - mulVar (ZMod 2) (Equiv.Perm (Fin n)) (m a) z ∈ collapseRel m)
    (hμσ : ∀ z, μ (σ z) - mulVar (ZMod 2) (Equiv.Perm (Fin n)) (m a) z ∈ collapseRel m) :
    ∃ (Fσ : B.collapsedHomology m →ₗ[ZMod 2] A.collapsedHomology m)
      (Fμ : A.collapsedHomology m →ₗ[ZMod 2] B.collapsedHomology m),
      IsInduced B m A m σ Fσ ∧ IsInduced A m B m μ Fμ ∧
        Fσ ∘ₗ Fμ = A.collapsedVar m ∧ Fμ ∘ₗ Fσ = B.collapsedVar m := by
  obtain ⟨Fσ, hFσ⟩ := (B.existsUnique_isInduced m A m σ (collapseRel_le_comap σ hσU)
    (hσd 0)).exists
  obtain ⟨Fμ, hFμ⟩ := (A.existsUnique_isInduced m B m μ (collapseRel_le_comap μ hμU)
    (hμd 0)).exists
  exact ⟨Fσ, Fμ, hFσ, hFμ, hFσ.comp_eq_collapsedVar hFμ a hσμ,
    hFμ.comp_eq_collapsedVar hFσ a hμσ⟩

/-- The forgetful map commutes with the variables. -/
theorem collapsedVar_comp_of_isInduced_id {G : Diagram n} {m' : Fin (l' + 1) → Fin n}
    {m : Fin (l + 1) → Fin n} (h0 : m' 0 ∈ Set.range m)
    {i : G.collapsedHomology m' →ₗ[ZMod 2] G.collapsedHomology m}
    (hi : IsInduced G m' G m LinearMap.id i) :
    G.collapsedVar m ∘ₗ i = i ∘ₗ G.collapsedVar m' := by
  obtain ⟨a, ha⟩ := h0
  exact ((G.isInduced_mulVar_mark m a).comp hi).unique
    (by simpa [ha] using hi.comp (G.isInduced_collapsedVar m'))

/-- **The maps of a join.**  Let `G'` have the `X`s of `S` and its `O`s exchanged in the columns
`j` and `j'`, let `P` be closed under following the link of `S` and contain `j'` but not `j`,
and let `σ` and `μ` commute with the marked variables and intertwine all counts by the
multiplicities at the `X`s up to the relations, both composites being `U_j`.  Then there are maps
`F` and `E` between the homology of `S` marked by `m` and that of `G'` marked by all of `m` but
`j'` with `F E = 0`, `F f E = v` and `E F f + f E F = v` for the operator `f` of `P`, commuting
with the variable and with the operators of the sets closed under following both links. -/
theorem exists_joinMaps {S G' : Diagram n} {j j' : Fin n} (hX : G'.X = S.X)
    (hO : G'.O = S.O * Equiv.swap j j') {P : Finset (Fin n)}
    (hP : ∀ c, c ∈ P ↔ S.next c ∈ P) (hjP : j ∉ P) (hj'P : j' ∈ P)
    {m : Fin (l + 1 + 1) → Fin n} {m' : Fin (l + 1) → Fin n}
    (hm : Set.range m = insert j' (Set.range m')) (hj : j ∈ Set.range m')
    (hj' : j' ∉ Set.range m') (σ μ : Gens n →ₗ[ZMod 2] Gens n)
    (hσU : ∀ t, σ ∘ₗ mulVar (ZMod 2) (Equiv.Perm (Fin n)) (m t) =
      mulVar (ZMod 2) (Equiv.Perm (Fin n)) (m t) ∘ₗ σ)
    (hμU : ∀ t, μ ∘ₗ mulVar (ZMod 2) (Equiv.Perm (Fin n)) (m t) =
      mulVar (ZMod 2) (Equiv.Perm (Fin n)) (m t) ∘ₗ μ)
    (hσd : ∀ v z, σ (G'.countOp (ZMod 2) ∅ v z) - S.countOp (ZMod 2) ∅ v (σ z) ∈ collapseRel m)
    (hμd : ∀ v z, μ (S.countOp (ZMod 2) ∅ v z) - G'.countOp (ZMod 2) ∅ v (μ z) ∈ collapseRel m)
    (hσμ : ∀ z, σ (μ z) - mulVar (ZMod 2) (Equiv.Perm (Fin n)) j z ∈ collapseRel m)
    (hμσ : ∀ z, μ (σ z) - mulVar (ZMod 2) (Equiv.Perm (Fin n)) j z ∈ collapseRel m) :
    ∃ (F : S.collapsedHomology m →ₗ[ZMod 2] G'.collapsedHomology m')
      (E : G'.collapsedHomology m' →ₗ[ZMod 2] S.collapsedHomology m),
      F ∘ₗ S.collapsedVar m = G'.collapsedVar m' ∘ₗ F ∧
      E ∘ₗ G'.collapsedVar m' = S.collapsedVar m ∘ₗ E ∧
      F ∘ₗ E = 0 ∧
      IsInduced G' m' S m σ E ∧
      (∀ (z : Gens n) (hz : S.collapsedBoundary m (Submodule.Quotient.mk z) = 0) (y : Gens n),
        G'.countOp (ZMod 2) ∅ 0 (μ z) + (mulVar (ZMod 2) (Equiv.Perm (Fin n)) j +
            mulVar (ZMod 2) (Equiv.Perm (Fin n)) j') y ∈ collapseRel m' →
          ∃ hy : G'.collapsedBoundary m' (Submodule.Quotient.mk y) = 0,
            F (Submodule.Quotient.mk ⟨Submodule.Quotient.mk z, hz⟩) =
              Submodule.Quotient.mk ⟨Submodule.Quotient.mk y, hy⟩) ∧
      (∀ f, IsInduced S m S m (S.oneXOp P) f →
        F ∘ₗ f ∘ₗ E = G'.collapsedVar m' ∧ E ∘ₗ F ∘ₗ f + f ∘ₗ E ∘ₗ F = S.collapsedVar m) ∧
      ∀ D : Finset (Fin n), (∀ c, c ∈ D ↔ G'.next c ∈ D) → ∀ f f',
        IsInduced S m S m (S.oneXOp D) f → IsInduced G' m' G' m' (G'.oneXOp D) f' →
          F ∘ₗ f = f' ∘ₗ F ∧ E ∘ₗ f' = f ∘ₗ E := by
  obtain ⟨i, fP, e, hi, hfP, he, hff, hdec⟩ :=
    exists_decomposition_insertMark hX hO hP hjP hj'P hm hj hj'
  obtain ⟨a, ha⟩ : j ∈ Set.range m := hm ▸ Set.mem_insert_of_mem _ hj
  obtain ⟨Fσ, Fμ, hFσ, hFμ, hσμ', hμσ'⟩ :=
    exists_switchMaps_collapsed σ μ hσU hμU hσd hμd a (ha ▸ hσμ) (ha ▸ hμσ)
  have hvi : G'.collapsedVar m ∘ₗ i = i ∘ₗ G'.collapsedVar m' :=
    collapsedVar_comp_of_isInduced_id (hm ▸ Set.mem_insert_of_mem _ ⟨0, rfl⟩) hi
  obtain ⟨F, E, hE, hF, hFv, hEv, hFE, hP', hD'⟩ :=
    exists_joinMaps_of_decomposition i fP e he hff Fσ Fμ
      (G'.collapsedVar m) (G'.collapsedVar m') (S.collapsedVar m) hvi
    (comp_collapsedVar_of_isInduced_oneXOp hfP).symm hσμ' hμσ'
  have hE' : IsInduced G' m' S m σ E := by
    rw [hE]
    have h := hFσ.comp hi
    rw [LinearMap.comp_id] at h
    exact h
  refine ⟨F, E, hFv, hEv, hFE, hE', fun z hz y hy => ?_, fun f hf => hP' f
    (hFμ.comp_oneXOp (oneXOp_mem_of_forall_countOp μ hμd P) hf hfP)
    (hFσ.comp_oneXOp (oneXOp_mem_of_forall_countOp σ hσd P) hfP hf), fun D hD f f' hf hf' => ?_⟩
  · obtain ⟨hz', hμz⟩ := hFμ z hz
    obtain ⟨hy', p, hp⟩ := hdec _ hz' y hy
    exact ⟨hy', hF _ p _ (hμz.trans hp)⟩
  obtain ⟨g, hg⟩ := G'.exists_oneXOp_isInduced m hD
  exact hD' g f' f ((hg.comp hi).unique (by simpa using hi.comp hf'))
    (G'.commute_of_isInduced_oneXOp hg hfP)
    (hFμ.comp_oneXOp (oneXOp_mem_of_forall_countOp μ hμd D) hf hg)
    (hFσ.comp_oneXOp (oneXOp_mem_of_forall_countOp σ hσd D) hg hf)

/-- The map of a switch intertwines the counts by the multiplicities at the `X`s. -/
theorem IsOSwitch.switchMap_countOp_sub_mem {G G' : Diagram n} {j j' : Fin n}
    (h : IsOSwitch G G' j j') {m : Fin (l + 1) → Fin n} (hjm : j ∈ Set.range m)
    (hjm' : j' ∈ Set.range m) (v : Fin n → ℤ) (z : Gens n) :
    switchMap G j j' (G.countOp (ZMod 2) ∅ v z) - G'.countOp (ZMod 2) ∅ v (switchMap G j j' z) ∈
      collapseRel m :=
  h.switchMap_sub_mem hjm hjm' v (fun _ => 1) (fun x a => by simp only [countOp_single, one_smul])
    (fun x a => by simp only [countOp_single, one_smul]) z

/-- The map of a switch back intertwines the counts by the multiplicities at the `X`s. -/
theorem IsOSwitch.switchMapBack_countOp_sub_mem {G G' : Diagram n} {j j' : Fin n}
    (h : IsOSwitch G G' j j') {m : Fin (l + 1) → Fin n} (hjm : j ∈ Set.range m)
    (hjm' : j' ∈ Set.range m) (v : Fin n → ℤ) (z : Gens n) :
    switchMapBack G j j' (G'.countOp (ZMod 2) ∅ v z) -
        G.countOp (ZMod 2) ∅ v (switchMapBack G j j' z) ∈ collapseRel m :=
  h.switchMapBack_sub_mem hjm hjm' v (fun _ => 1)
    (fun x a => by simp only [countOp_single, one_smul])
    (fun x a => by simp only [countOp_single, one_smul]) z

/-- **The maps of a join at a switch of `O`s.**  For a switch of the `O`s of the columns `j` and
`j'` of two components and markings of both diagrams, that of the second lacking only `j'`, there
are maps `F` and `E` of the homologies with `F E = 0`, `F f E = v` and `E F f + f E F = v` for the
operator `f` of the component of `j'`, commuting with the variable and with the operators of the
unions of components of the second diagram. -/
theorem IsOSwitch.exists_joinMaps {S G' : Diagram n} {j j' : Fin n} (h : IsOSwitch S G' j j')
    {m : Fin (l + 1 + 1) → Fin n} {m' : Fin (l + 1) → Fin n}
    (hm : Set.range m = insert j' (Set.range m')) (hj : j ∈ Set.range m')
    (hj' : j' ∉ Set.range m') :
    ∃ (F : S.collapsedHomology m →ₗ[ZMod 2] G'.collapsedHomology m')
      (E : G'.collapsedHomology m' →ₗ[ZMod 2] S.collapsedHomology m),
      F ∘ₗ S.collapsedVar m = G'.collapsedVar m' ∘ₗ F ∧
      E ∘ₗ G'.collapsedVar m' = S.collapsedVar m ∘ₗ E ∧
      F ∘ₗ E = 0 ∧
      IsInduced G' m' S m (switchMapBack S j j') E ∧
      (∀ (z : Gens n) (hz : S.collapsedBoundary m (Submodule.Quotient.mk z) = 0) (y : Gens n),
        G'.countOp (ZMod 2) ∅ 0 (switchMap S j j' z) + (mulVar (ZMod 2) (Equiv.Perm (Fin n)) j +
            mulVar (ZMod 2) (Equiv.Perm (Fin n)) j') y ∈ collapseRel m' →
          ∃ hy : G'.collapsedBoundary m' (Submodule.Quotient.mk y) = 0,
            F (Submodule.Quotient.mk ⟨Submodule.Quotient.mk z, hz⟩) =
              Submodule.Quotient.mk ⟨Submodule.Quotient.mk y, hy⟩) ∧
      (∀ f, IsInduced S m S m (S.oneXOp (S.columns (S.comp j'))) f →
        F ∘ₗ f ∘ₗ E = G'.collapsedVar m' ∧ E ∘ₗ F ∘ₗ f + f ∘ₗ E ∘ₗ F = S.collapsedVar m) ∧
      ∀ D : Finset (Fin n), (∀ c, c ∈ D ↔ G'.next c ∈ D) → ∀ f f',
        IsInduced S m S m (S.oneXOp D) f → IsInduced G' m' G' m' (G'.oneXOp D) f' →
          F ∘ₗ f = f' ∘ₗ F ∧ E ∘ₗ f' = f ∘ₗ E := by
  have hjm : j ∈ Set.range m := hm ▸ Set.mem_insert_of_mem _ hj
  have hjm' : j' ∈ Set.range m := hm ▸ Set.mem_insert _ _
  exact Diagram.exists_joinMaps h.2.1 h.2.2.1 (P := S.columns (S.comp j'))
    (fun c => by rw [mem_columns, mem_columns, S.comp_next])
    (fun e => h.2.2.2 ((S.mem_columns).1 e)) ((S.mem_columns).2 rfl) hm hj hj'
    (switchMapBack S j j') (switchMap S j j') (fun t => switchMapBack_comp_mulVar _)
    (fun t => switchMap_comp_mulVar _) (h.switchMapBack_countOp_sub_mem hjm hjm')
    (h.switchMap_countOp_sub_mem hjm hjm')
    (fun z => by rw [← LinearMap.comp_apply, switchMapBack_comp_switchMap, sub_self]
                 exact zero_mem _)
    fun z => by rw [← LinearMap.comp_apply, switchMap_comp_switchMapBack, sub_self]
                exact zero_mem _

end Diagram

end Grid
