/-
The arguments of the value of a surface datum.
-/
import Canon.Lemmas.CategoryTheory.SymmetricWordSubst
import Canon.Lemmas.Frobenius.OpenClosed.StateSumGlue

/-!
# The arguments of the value of a surface datum

Substitution commutes with the value, and evaluated at one argument for every piece the value is
a morphism from all the arguments.

## Main results

* `OpenClosedTFT.StateSum.subst_value`.
* `OpenClosedTFT.StateSum.hasArgs_value`.
-/

open CategoryTheory MonoidalCategory MonObj SymmetricWord Function

universe w₁ w₂ w₃ w w' v u

namespace OpenClosedTFT.StateSum

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]
  (K : KnowledgeableFrobenius V)

section Subst

variable {ν : Type w} [DecidableEq ν] {X : ν → V} {ν' : Type w'} [DecidableEq ν'] {X' : ν' → V}
  {γ : Type w₁} {α : Type w₂} [Fintype γ] [Fintype α] (d : SurfaceDatum.{w₁, w₂, w₃} γ α)
  (P : γ → Multi X K.C) (Q : α → Multi X K.A)

/-- Substitution commutes with the value. -/
theorem subst_value {u : ∀ a, Multi X' (X a)} (hu : ∀ a, Multi.tensor (u a) (u a) = 0) :
    Multi.subst u (value K d P Q) =
      value K d (fun c => Multi.subst u (P c)) fun a => Multi.subst u (Q a) := by
  classical
  let := Fintype.ofFinite d.Comp
  have hL : ∀ L, Multi.subst u (cycleValue K Q L) =
      cycleValue K (fun a => Multi.subst u (Q a)) L := by
    intro L
    rw [cycleValue, cycleValue, pull, pull, Multi.subst_map]
    congr 1
    exact (map_list_prod (Multi.substHom (M := K.A) hu) (L.map Q)).trans (by rw [List.map_map]; rfl)
  rw [value_eq, value_eq]
  refine (map_prod (Multi.substHom (M := 𝟙_ V) hu) _ _).trans (Finset.prod_congr rfl fun p _ => ?_)
  change Multi.subst u (counitC K _) = _
  rw [counitC, counitC, Multi.subst_map]
  congr 1
  change Multi.substHom hu (componentValue K d P Q p) = _
  simp only [componentValue, cycleProd, map_mul, map_pow, map_prod]
  simp only [Multi.substHom, MonoidHom.coe_mk, OneHom.coe_mk, Multi.subst_point hu, handleElement,
    hL]

end Subst

section Args

variable {γ : Type w₁} {α : Type w₂} [Fintype γ] [Fintype α] [DecidableEq γ] [DecidableEq α]
  (d : SurfaceDatum.{w₁, w₂, w₃} γ α)

omit [Fintype γ] [Fintype α] in
/-- The names gathered along a list. -/
theorem mem_foldr_union {ι ν : Type*} [DecidableEq ν] (S : ι → Finset ν) (l : List ι) (z : ν) :
    z ∈ l.foldr (fun i T => S i ∪ T) ∅ ↔ ∃ i ∈ l, z ∈ S i := by
  induction l with
  | nil => simp
  | cons i l ih => simp [ih]

omit [Fintype γ] [Fintype α] in
/-- The value of a boundary cycle without repetitions has its intervals as arguments. -/
theorem hasArgs_cycleValue {L : List α} (hL : L.Nodup) :
    Multi.HasArgs (L.toFinset.image (Sum.inr : α → γ ⊕ α))
      (cycleValue K (fun a => intervalArg K (γ := γ) a) L) := by
  have h := Multi.HasArgs.listProd (X := pieceObj K (γ := γ) (α := α)) (M := K.A)
    (fun a => {Sum.inr a}) (fun a => intervalArg K a) (l := L)
    (hL.imp fun h => Finset.disjoint_singleton.2 fun e => h (Sum.inr.inj e))
    fun a _ => (Multi.isArgs_atom (Sum.inr a : γ ⊕ α)).hasArgs
  have e : L.toFinset.image (Sum.inr : α → γ ⊕ α) = L.foldr (fun a T => {Sum.inr a} ∪ T) ∅ := by
    ext z
    simp only [mem_foldr_union, Finset.mem_image, List.mem_toFinset, Finset.mem_singleton]
    exact exists_congr fun a => and_congr_right fun _ => eq_comm
  rw [e]
  exact h.map _

omit [Fintype γ] in
/-- The product over the cycles in a closed set has its intervals as arguments. -/
theorem hasArgs_cycleProd {σ : Equiv.Perm α} {t : Finset α} (ht : ∀ x, σ x ∈ t ↔ x ∈ t) :
    Multi.HasArgs (t.image (Sum.inr : α → γ ⊕ α))
      (cycleProd σ (cycleValue K (fun a => intervalArg K (γ := γ) a)) t) := by
  obtain ⟨Ls, h₁, h₂, h₃, h₄⟩ := exists_cycleLists t ht
  rw [← prod_map_eq_cycleProd (cycleValue_rotate K _) h₁ h₂ h₃ h₄]
  obtain ⟨hn, hd⟩ := List.nodup_flatten.1 h₃
  have h := Multi.HasArgs.listProd (X := pieceObj K (γ := γ) (α := α)) (M := K.C)
    (fun L => L.toFinset.image Sum.inr) (fun L => cycleValue K (fun a => intervalArg K a) L)
    (l := Ls) (hd.imp fun {L M} h => by
      rw [Finset.disjoint_left]
      rintro z hz hz'
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨y, hy, e⟩ := Finset.mem_image.1 hz'
      obtain rfl := Sum.inr.inj e
      exact h (List.mem_toFinset.1 hx) (List.mem_toFinset.1 hy))
    fun L hL => hasArgs_cycleValue K (hn L hL)
  have e : t.image (Sum.inr : α → γ ⊕ α) =
      Ls.foldr (fun L T => L.toFinset.image Sum.inr ∪ T) ∅ := by
    ext z
    simp only [mem_foldr_union, Finset.mem_image, List.mem_toFinset, ← h₄, List.mem_flatten]
    exact ⟨fun ⟨x, ⟨L, hL, hx⟩, e⟩ => ⟨L, hL, x, hx, e⟩,
      fun ⟨L, hL, x, hx, e⟩ => ⟨x, ⟨L, hL, hx⟩, e⟩⟩
  rw [e]
  exact h

/-- Evaluated at one argument for every piece, the value has all of them as arguments. -/
theorem hasArgs_value :
    Multi.HasArgs (Finset.univ : Finset (γ ⊕ α))
      (value K d (fun c => circleArg K c) fun a => intervalArg K a) := by
  classical
  let := Fintype.ofFinite d.Comp
  rw [value_eq]
  let Sc := fun p => (Finset.univ.filter fun c => d.circ c = p).image (Sum.inl : γ → γ ⊕ α)
  let Si := fun p => (Finset.univ.filter fun a => d.intv a = p).image (Sum.inr : α → γ ⊕ α)
  have hcomp : ∀ p, Multi.HasArgs (Sc p ∪ Si p)
      (componentValue K d (fun c => circleArg K c) (fun a => intervalArg K a) p) := by
    intro p
    have h₁ : Multi.HasArgs (∅ : Finset (γ ⊕ α))
        ((handleElement K : Multi (pieceObj K (γ := γ) (α := α)) K.C) ^ d.genus p *
          cycleValue K (fun a => intervalArg K (γ := γ) a) [] ^ d.windows p) := by
      have h₀ : Multi.HasArgs (∅ : Finset (γ ⊕ α))
          (cycleValue K (fun a => intervalArg K (γ := γ) a) []) := by
        simpa using hasArgs_cycleValue K (γ := γ) (List.nodup_nil (α := α))
      have h' := ((Multi.hasArgs_point (X := pieceObj K (γ := γ) (α := α)) (handle K.C)).pow
        (d.genus p)).mul (Finset.disjoint_empty_left _) (h₀.pow (d.windows p))
      rw [Finset.empty_union] at h'
      exact h'
    have h₂ : Multi.HasArgs (Sc p)
        (∏ c ∈ Finset.univ.filter (fun c => d.circ c = p), circleArg K (α := α) c) := by
      have := Multi.HasArgs.finsetProd (X := pieceObj K (γ := γ) (α := α)) (M := K.C)
        (s := Finset.univ.filter fun c => d.circ c = p) (S := fun c => {Sum.inl c})
        (f := fun c => circleArg K c)
        (fun c _ c' _ h => Finset.disjoint_singleton.2 fun e => h (Sum.inl.inj e))
        fun c _ => (Multi.isArgs_atom (Sum.inl c : γ ⊕ α)).hasArgs
      rwa [Finset.biUnion_singleton] at this
    have h₃ := hasArgs_cycleProd K (γ := γ) (succ_mem_component d p)
    have h₁₂ := h₁.mul (Finset.disjoint_empty_left _) h₂
    rw [Finset.empty_union] at h₁₂
    refine h₁₂.mul ?_ h₃
    rw [Finset.disjoint_left]
    rintro z hz hz'
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨y, -, e⟩ := Finset.mem_image.1 hz'
    exact Sum.inr_ne_inl e
  have h := Multi.HasArgs.finsetProd (X := pieceObj K (γ := γ) (α := α)) (M := 𝟙_ V)
    (s := Finset.univ) (S := fun p => Sc p ∪ Si p)
    (f := fun p => counitC K (componentValue K d (fun c => circleArg K c)
      (fun a => intervalArg K a) p))
    (fun p _ q _ hpq => by
      rw [Function.onFun, Finset.disjoint_left]
      rintro (c | a) hz hz' <;> simp [Sc, Si] at hz hz' <;> exact hpq (hz.symm.trans hz'))
    fun p _ => (hcomp p).map _
  convert h using 1
  ext (c | a) <;> simp [Sc, Si]

end Args

end OpenClosedTFT.StateSum
