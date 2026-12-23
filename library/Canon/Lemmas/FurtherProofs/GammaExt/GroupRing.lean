import Canon.Lemmas.FurtherProofs.GammaExt.Acyclic
import Canon.Lemmas.FurtherProofs.GammaExt.RegularFamily
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.RingTheory.Ideal.Span

/-!
# The group rings of the groups `ℤᵐ`

The group ring of `ℤᵐ`, as a functor of the finite pointed set `⟨m⟩`, and its elements `xᵢ - 1`,
where `xᵢ` is the `i`-th basis vector.  These elements form a regular family, and they generate the
kernel of the map to the group ring of `ℤ⁰`.

## Main definitions and results

* `HigherCat.GammaExt.groupRing`: the functor of group rings.
* `HigherCat.GammaExt.coordinate`: the elements `xᵢ - 1`.
* `HigherCat.GammaExt.isRegularFamily_coordinate`: these elements form a regular family.
* `HigherCat.GammaExt.exists_sum_coordinate`: the kernel of the augmentation.
-/

open CategoryTheory

namespace HigherCat.GammaExt

/-- The group ring of `ℤᵐ`. -/
abbrev GroupRing (m : ℕ) : Type :=
  AddMonoidAlgebra ℤ (Fin m → ℤ)

/-- The homomorphism from `ℤᵐ` to `ℤᵏ` of a map of pointed sets from `⟨m⟩` to `⟨k⟩`. -/
def latticeMap {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k) : (Fin m → ℤ) →+ (Fin k → ℤ) :=
  tuplePush ((Functor.const SegalGamma).obj (AddCommGrpCat.of ℤ)) f

/-- The homomorphism between the group rings of `ℤᵐ` and `ℤᵏ` of a map of pointed sets from `⟨m⟩` to
`⟨k⟩`. -/
noncomputable def ringMap {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k) :
    GroupRing m →+* GroupRing k :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (latticeMap f)

theorem latticeMap_id (m : SegalGamma) : latticeMap (𝟙 m) = AddMonoidHom.id _ :=
  congrArg AddCommGrpCat.Hom.hom
    ((tuples.obj ((Functor.const SegalGamma).obj (AddCommGrpCat.of ℤ))).map_id m)

theorem latticeMap_comp {m k l : ℕ} (f : @Quiver.Hom SegalGamma _ m k)
    (g : @Quiver.Hom SegalGamma _ k l) :
    latticeMap (f ≫ g) = (latticeMap g).comp (latticeMap f) :=
  congrArg AddCommGrpCat.Hom.hom
    ((tuples.obj ((Functor.const SegalGamma).obj (AddCommGrpCat.of ℤ))).map_comp f g)

theorem ringMap_id (m : SegalGamma) : ringMap (𝟙 m) = RingHom.id _ := by
  rw [ringMap, latticeMap_id, AddMonoidAlgebra.mapDomainRingHom_id]

theorem ringMap_comp {m k l : ℕ} (f : @Quiver.Hom SegalGamma _ m k)
    (g : @Quiver.Hom SegalGamma _ k l) : ringMap (f ≫ g) = (ringMap g).comp (ringMap f) := by
  rw [ringMap, latticeMap_comp, AddMonoidAlgebra.mapDomainRingHom_comp]
  rfl

/-- The group rings of the groups `ℤᵐ`, as a functor on finite pointed sets. -/
noncomputable def groupRing : SegalGamma ⥤ AddCommGrpCat.{0} where
  obj := fun m : ℕ => AddCommGrpCat.of (GroupRing m)
  map f := AddCommGrpCat.ofHom (ringMap f).toAddMonoidHom
  map_id m := congrArg (fun t => AddCommGrpCat.ofHom (RingHom.toAddMonoidHom t)) (ringMap_id m)
  map_comp f g :=
    congrArg (fun t => AddCommGrpCat.ofHom (RingHom.toAddMonoidHom t)) (ringMap_comp f g)

/-- The element `xᵢ - 1` of the group ring of `ℤᵐ`, for the point `i` of `⟨m⟩`, and zero for the
base point. -/
noncomputable def pointElement {m : ℕ} (z : Fin (m + 1)) : GroupRing m :=
  Fin.cases (motive := fun _ => GroupRing m) 0
    (fun i => AddMonoidAlgebra.single (Pi.single i 1) 1 - 1) z

/-- The elements `xᵢ - 1` of the group ring of `ℤᵐ`. -/
noncomputable abbrev coordinate {m : ℕ} (i : Fin m) : GroupRing m :=
  pointElement i.succ

theorem latticeMap_single {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k) (i : Fin m) (j : Fin k) :
    latticeMap f (Pi.single i 1) j = if f.hom.toFun i.succ = j.succ then 1 else 0 :=
  tuplePush_single ((Functor.const SegalGamma).obj (AddCommGrpCat.of ℤ)) f i (1 : ℤ) j

theorem ringMap_pointElement {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k) (z : Fin (m + 1)) :
    ringMap f (pointElement z) = pointElement (f.hom.toFun z) := by
  refine Fin.cases ?_ (fun i => ?_) z
  · rw [f.hom.map_point]
    exact map_zero _
  · have h : ringMap f (coordinate i) =
        AddMonoidAlgebra.single (latticeMap f (Pi.single i 1)) 1 - 1 := by
      change ringMap f (AddMonoidAlgebra.single (Pi.single i 1) 1 - 1) = _
      rw [map_sub, map_one]
      exact congrArg (· - 1) AddMonoidAlgebra.mapDomain_single
    rw [h]
    rcases Fin.eq_zero_or_eq_succ (f.hom.toFun i.succ) with h' | ⟨l, h'⟩
    · have h0 : latticeMap f (Pi.single i 1) = 0 := funext fun j => by
        rw [latticeMap_single, h', if_neg (Fin.succ_ne_zero j).symm]
        rfl
      rw [h0, h']
      exact sub_self _
    · have h0 : latticeMap f (Pi.single i 1) = Pi.single l 1 := funext fun j => by
        rw [latticeMap_single, h', Pi.single_apply]
        exact if_congr ⟨fun h => (Fin.succ_injective _ h).symm, fun h => congrArg _ h.symm⟩ rfl rfl
      rw [h0, h']
      rfl

/-- A subgroup of `ℤᵐ` that contains the basis vectors is everything. -/
theorem mem_of_single_mem {m : ℕ} (S : AddSubgroup (Fin m → ℤ)) (h : ∀ i, Pi.single i 1 ∈ S)
    (a : Fin m → ℤ) : a ∈ S := by
  rw [← Finset.univ_sum_single a]
  refine S.sum_mem fun i _ => ?_
  have h' : (Pi.single i (a i) : Fin m → ℤ) = a i • Pi.single i 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [h']
  exact S.zsmul_mem (h i) _

/-- If an endomorphism of the pointed set `⟨m⟩` changes the elements `xᵢ - 1` by elements of an
ideal, then it changes every element by an element of the ideal. -/
theorem sub_ringMap_mem {m : ℕ} (f : @Quiver.Hom SegalGamma _ m m) (I : Ideal (GroupRing m))
    (h : ∀ i, coordinate i - ringMap f (coordinate i) ∈ I) (r : GroupRing m) :
    r - ringMap f r ∈ I := by
  let X : (Fin m → ℤ) → GroupRing m := fun a => AddMonoidAlgebra.single a 1
  have hX : ∀ a b, X (a + b) = X a * X b := fun a b => by
    rw [AddMonoidAlgebra.single_mul_single, one_mul]
  have hX0 : X 0 = 1 := rfl
  have hf : ∀ a, ringMap f (X a) = X (latticeMap f a) := fun a => AddMonoidAlgebra.mapDomain_single
  let S : AddSubgroup (Fin m → ℤ) :=
    { carrier := {a | X a - ringMap f (X a) ∈ I}
      zero_mem' := by
        change X 0 - ringMap f (X 0) ∈ I
        rw [hX0, map_one, sub_self]
        exact I.zero_mem
      add_mem' := fun {a b} ha hb => by
        change X (a + b) - ringMap f (X (a + b)) ∈ I
        rw [hX, map_mul]
        have h' : X a * X b - ringMap f (X a) * ringMap f (X b) =
            X a * (X b - ringMap f (X b)) + ringMap f (X b) * (X a - ringMap f (X a)) := by ring
        rw [h']
        exact I.add_mem (I.mul_mem_left _ hb) (I.mul_mem_left _ ha)
      neg_mem' := fun {a} ha => by
        change X (-a) - ringMap f (X (-a)) ∈ I
        have h₁ : X (-a) * X a = 1 := by rw [← hX, neg_add_cancel, hX0]
        have h₂ : ringMap f (X (-a)) * ringMap f (X a) = 1 := by rw [← map_mul, h₁, map_one]
        have h' : X (-a) - ringMap f (X (-a)) =
            -(X (-a) * ringMap f (X (-a))) * (X a - ringMap f (X a)) := by
          linear_combination -X (-a) * h₂ + ringMap f (X (-a)) * h₁
        rw [h']
        exact I.mul_mem_left _ ha }
  have hS : ∀ a, X a - ringMap f (X a) ∈ I := mem_of_single_mem S fun i => by
    have h' := h i
    change X (Pi.single i 1) - 1 - ringMap f (X (Pi.single i 1) - 1) ∈ I at h'
    rwa [map_sub, map_one, sub_sub_sub_cancel_right] at h'
  induction r using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, sub_zero]; exact I.zero_mem
  | add x y hx hy => rw [map_add, add_sub_add_comm]; exact I.add_mem hx hy
  | single a n =>
    have h' : AddMonoidAlgebra.single a n = n • X a := by
      rw [AddMonoidAlgebra.smul_single', mul_one]
    rw [h', map_zsmul, ← smul_sub]
    exact zsmul_mem (hS a) n

/-- The map of `⟨m⟩` that sends the points in `s` to the base point and keeps the others. -/
def collapseOn {m : ℕ} (s : Finset (Fin m)) : @Quiver.Hom SegalGamma _ m m :=
  SegalGamma.ofFun fun i => if i ∈ s then 0 else i.succ

theorem ringMap_collapseOn_of_mem {m : ℕ} {s : Finset (Fin m)} {i : Fin m} (hi : i ∈ s) :
    ringMap (collapseOn s) (coordinate i) = 0 :=
  (ringMap_pointElement _ _).trans (congrArg pointElement (if_pos hi))

theorem ringMap_collapseOn_of_notMem {m : ℕ} {s : Finset (Fin m)} {i : Fin m} (hi : i ∉ s) :
    ringMap (collapseOn s) (coordinate i) = coordinate i :=
  (ringMap_pointElement _ _).trans (congrArg pointElement (if_neg hi))

/-- The elements that die when the points in `s` go to the base point are combinations of the
elements `xᵢ - 1` with `i` in `s`. -/
theorem exists_sum_of_ringMap_eq_zero {m : ℕ} (s : Finset (Fin m)) (r : GroupRing m)
    (h : ringMap (collapseOn s) r = 0) :
    ∃ c : Fin m → GroupRing m, (∀ i ∉ s, c i = 0) ∧ ∑ i, c i * coordinate i = r := by
  have h' := sub_ringMap_mem (collapseOn s)
    (Ideal.span (Set.range fun i => if i ∈ s then coordinate i else 0)) (fun i => by
      by_cases hi : i ∈ s
      · rw [ringMap_collapseOn_of_mem hi, sub_zero]
        exact Ideal.subset_span ⟨i, if_pos hi⟩
      · rw [ringMap_collapseOn_of_notMem hi, sub_self]
        exact Ideal.zero_mem _) r
  rw [h, sub_zero] at h'
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h'
  refine ⟨fun i => if i ∈ s then c i else 0, fun i hi => if_neg hi, ?_⟩
  rw [← hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  split_ifs
  · rfl
  · rw [zero_mul, smul_zero]

theorem coordinate_ne_zero {m : ℕ} (i : Fin m) : coordinate i ≠ 0 := fun h => by
  have h' := (AddMonoidAlgebra.single_left_inj one_ne_zero).1 (sub_eq_zero.1 h)
  have h1 := congrFun h' i
  rw [Pi.single_eq_same] at h1
  exact one_ne_zero h1

/-- The elements `xᵢ - 1` form a regular family. -/
theorem isRegularFamily_coordinate (m : ℕ) : IsRegularFamily (coordinate (m := m)) := by
  refine fun s p hp a r hr h => exists_sum_of_ringMap_eq_zero s a ?_
  have h' := congrArg (ringMap (collapseOn s)) h
  rw [map_mul, ringMap_collapseOn_of_notMem hp, map_sum, Finset.sum_eq_zero fun i _ => ?_] at h'
  · exact (mul_eq_zero.1 h'.symm).resolve_right (coordinate_ne_zero p)
  · rw [map_mul]
    by_cases hi : i ∈ s
    · rw [ringMap_collapseOn_of_mem hi, mul_zero]
    · rw [hr i hi, map_zero, zero_mul]

/-- The kernel of the map to the group ring of `ℤ⁰` is generated by the elements `xᵢ - 1`. -/
theorem exists_sum_coordinate {m : ℕ} (r : GroupRing m)
    (h : ringMap (SegalGamma.toZero m) r = 0) :
    ∃ c : Fin m → GroupRing m, ∑ i, c i * coordinate i = r := by
  obtain ⟨c, -, hc⟩ := exists_sum_of_ringMap_eq_zero Finset.univ r (by
    have h' : collapseOn (Finset.univ : Finset (Fin m)) =
        SegalGamma.toZero m ≫ SegalGamma.zeroTo m :=
      SegalGamma.hom_ext fun j => by
        refine Fin.cases rfl (fun i => ?_) j
        exact if_pos (Finset.mem_univ i)
    rw [h', ringMap_comp, RingHom.comp_apply, h, map_zero])
  exact ⟨c, hc⟩

end HigherCat.GammaExt
