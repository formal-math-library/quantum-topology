/-
A face of a cube of resolutions with one more crossing.
-/
import Canon.InstantonFloer.Natural
import Canon.Lemmas.FurtherProofs.SingularCube.AlongEmbeddings
import Canon.Lemmas.FurtherProofs.SingularCube.Lines

/-!
# The face of a cube with one more crossing

Let groups be given for the points of `{0, 1, 2}^(n + 1)`, whose lines have no homology.  Then the
face `{0} × {0, 1}^n` has the homology of its highest vertex `(0, 2, …, 2)`.

## Main definitions

* `FurtherProofs.SingularCube.raise n`: the cube `{0, 1}^n` in `{0, 1, 2}^n`.
* `FurtherProofs.SingularCube.consZero n A`: the face of the points with first coordinate zero.

## Main result

* `FurtherProofs.SingularCube.nonempty_homology_face_equiv`: the homology of the face.
-/

open SingularInstanton Function Finset

noncomputable section

namespace FurtherProofs.SingularCube

/-- The homology of a single group. -/
theorem nonempty_homology_singleton_equiv {V : Type*} [DecidableEq V] {M : V → Type}
    [∀ v, AddCommGroup (M v)] {f : ∀ v w, M v →+ M w} {v : V} {d : M v →+ M v} {n : ℕ}
    (h : f v v = (-1 : ℤ) ^ n • d) :
    Nonempty (Homology f {v} ≃+ homologyOfBoundary d) := by
  have hu (x y : M v) : (-1 : ℤ) ^ n • x = y ↔ x = (-1 : ℤ) ^ n • y := by
    rcases neg_one_pow_eq_or ℤ n with hn | hn
    · simp [hn]
    · simp [hn, neg_eq_iff_eq_neg]
  have ht (x : ∀ v, M v) : total f {v} x v = (-1 : ℤ) ^ n • d (x v) := by
    rw [total, sum_singleton, h]
    rfl
  let r : cycles f {v} →+ d.ker :=
    { toFun := fun x => ⟨x.1 v, by
        have h1 := x.2.2 v (mem_singleton_self v)
        rw [ht, hu, smul_zero] at h1
        exact h1⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hr : Function.Bijective r := by
    constructor
    · refine (injective_iff_map_eq_zero r).2 fun x hx => Subtype.ext (funext fun w => ?_)
      rcases eq_or_ne w v with rfl | hw
      · exact congrArg Subtype.val hx
      · exact x.2.1 w fun h => hw (mem_singleton.1 h)
    · intro y
      refine ⟨⟨Pi.single v y.1, fun w hw => Pi.single_eq_of_ne (fun h => hw (mem_singleton.2 h)) _,
        fun w hw => ?_⟩, Subtype.ext (Pi.single_eq_same v y.1)⟩
      obtain rfl := mem_singleton.1 hw
      rw [ht, Pi.single_eq_same, show d y.1 = 0 from y.2, smul_zero]
  refine ⟨QuotientAddGroup.congr _ _ (AddEquiv.ofBijective r hr) ?_⟩
  ext y
  constructor
  · rintro ⟨x, ⟨-, z, hz⟩, rfl⟩
    refine ⟨(-1 : ℤ) ^ n • z v, ?_⟩
    rw [map_zsmul, ← ht]
    exact hz v (mem_singleton_self v)
  · rintro ⟨z, hz⟩
    obtain ⟨x, rfl⟩ := hr.2 y
    refine ⟨x, ⟨x.2.1, Pi.single v ((-1 : ℤ) ^ n • z), fun w hw => ?_⟩, rfl⟩
    obtain rfl := mem_singleton.1 hw
    rw [ht, Pi.single_eq_same, map_zsmul, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
      one_pow, one_smul]
    exact hz

/-- The vertices of the cube `{0, 1}^n` in `{0, 1, 2}^n`. -/
def raise (n : ℕ) : (Fin n → Fin 2) ↪ (Fin n → Fin 3) :=
  ⟨fun v k => (v k).castSucc, fun _ _ h => funext fun k => Fin.castSucc_injective 2 (congrFun h k)⟩

/-- The vertices whose first coordinate is zero. -/
def consZero (n : ℕ) (A : Type*) [Zero A] : (Fin n → A) ↪ (Fin (n + 1) → A) :=
  ⟨Fin.cons (α := fun _ => A) 0, Fin.cons_right_injective (α := fun _ => A) 0⟩

theorem consZero_tail {n : ℕ} {A : Type*} [Zero A] {u : Fin (n + 1) → A} (h : u 0 = 0) :
    consZero n A (Fin.tail u) = u := by
  conv_rhs => rw [← Fin.cons_self_tail u, h]
  rfl

theorem mem_corner {n k : ℕ} {v : Fin n → Fin 3} : v ∈ corner n k ↔ ∀ i, v i = 2 ↔ k ≤ i := by
  simp [corner]

theorem consZero_mem_corner {n k : ℕ} {v : Fin n → Fin 3} :
    consZero n (Fin 3) v ∈ corner (n + 1) (k + 1) ↔ v ∈ corner n k := by
  rw [mem_corner, mem_corner, Fin.forall_fin_succ]
  simp [consZero]

theorem corner_zero (n : ℕ) : corner n 0 = {fun _ => 2} := by
  ext v
  simp [mem_corner, funext_iff]

theorem corner_self (n : ℕ) : corner n n = univ.map (raise n) := by
  ext v
  rw [mem_corner]
  simp only [mem_map, mem_univ, true_and]
  constructor
  · intro h
    have h1 (i) : v i ≠ Fin.last 2 := fun h' => absurd ((h i).1 h') (by omega)
    exact ⟨fun i => (v i).castPred (h1 i), funext fun i => Fin.castSucc_castPred _ _⟩
  · rintro ⟨w, rfl⟩ i
    constructor
    · exact fun h => absurd h (Fin.castSucc_lt_last (w i)).ne
    · exact fun h => absurd h (by omega)

/-- The vertices of a complex that lie in `{0, 1}^n`. -/
theorem isComplexOn_raise {n : ℕ} {M : (Fin n → Fin 3) → Type*} [∀ v, AddCommGroup (M v)]
    {f : ∀ v w, M v →+ M w} (hf : ∀ v w, ¬w ≤ v → f v w = 0) {T : Finset (Fin n → Fin 3)}
    (hT : corner n n ⊆ T) (hc : IsComplexOn f T) :
    IsComplexOn (fun v w => f (raise n v) (raise n w)) univ := by
  rw [corner_self] at hT
  refine hc.comp _ hf hT fun v _ u _ h => ?_
  rw [← corner_self, mem_corner]
  refine fun i => ⟨fun h' => ?_, fun h' => absurd h' (by omega)⟩
  have h1 := h i
  rw [h'] at h1
  exact absurd h1 (Fin.castSucc_lt_last (v i)).not_ge

/-- The vertices of a complex whose first coordinate is zero. -/
theorem isComplexOn_consZero {n : ℕ} {M : (Fin (n + 1) → Fin 2) → Type*} [∀ v, AddCommGroup (M v)]
    {f : ∀ v w, M v →+ M w} (hf : ∀ v w, ¬w ≤ v → f v w = 0) (hc : IsComplexOn f univ) :
    IsComplexOn (fun v w => f (consZero n (Fin 2) v) (consZero n (Fin 2) w)) univ :=
  hc.comp _ hf (subset_univ _) fun _ _ _ _ h =>
    mem_map.2 ⟨_, mem_univ _, consZero_tail (Fin.le_zero_iff.1 (h 0))⟩

variable {n : ℕ} {M : (Fin (n + 1) → Fin 3) → Type} [∀ v, AddCommGroup (M v)]
  {D : ∀ v, M v →+ M v} {f : ∀ v w, M v →+ M w}

/-- **The face of a cube with one more crossing** has the homology of its highest vertex. -/
theorem nonempty_homology_face_equiv
    (hD : ∀ v, f v v = (-1 : ℤ) ^ (∑ k, (v k : ℕ)) • D v) (hf : ∀ v w, ¬w ≤ v → f v w = 0)
    (hc : ∀ k : Fin (n + 1), IsComplexOn f (corner (n + 1) k ∪ corner (n + 1) (k + 1)))
    (hk : ∀ k : Fin (n + 1), ∀ v ∈ corner (n + 1) k, IsExactOn f (line k v)) :
    Nonempty (Homology (fun v w => f (raise (n + 1) (consZero n (Fin 2) v))
        (raise (n + 1) (consZero n (Fin 2) w))) univ ≃+
      homologyOfBoundary (D (consZero n (Fin 3) fun _ => 2))) := by
  let g := consZero n (Fin 3)
  obtain ⟨e⟩ := nonempty_homology_corner_equiv (f := fun v w => f (g v) (g w))
    (fun _ _ h => hf _ _ fun h' => h fun i => h' i.succ) (fun k => by
      refine (hc k.succ).comp g hf (fun v' hv' => ?_) fun v _ u hu h => ?_
      · obtain ⟨v, hv, rfl⟩ := mem_map.1 hv'
        rw [mem_union] at hv ⊢
        exact hv.imp consZero_mem_corner.2 consZero_mem_corner.2
      · rw [← consZero_tail (Fin.le_zero_iff.1 (h 0))] at hu ⊢
        rw [mem_union] at hu
        exact mem_map_of_mem g (mem_union.2 (hu.imp consZero_mem_corner.1 consZero_mem_corner.1)))
    fun k v hv => by
      refine isExactOn_comp g ?_
      convert hk k.succ (g v) (consZero_mem_corner.2 hv) using 1
      ext u
      simp only [mem_map, line, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨w, hw, rfl⟩ i hi
        induction i using Fin.cases with
        | zero => rfl
        | succ i => exact hw i fun h => hi (congrArg _ h)
      · intro h
        exact ⟨Fin.tail u, fun i hi => h i.succ fun h' => hi (Fin.succ_injective _ h'),
          consZero_tail (h 0 (Fin.succ_ne_zero k).symm)⟩
  obtain ⟨e₁⟩ := nonempty_homology_singleton_equiv (f := fun v w => f (g v) (g w))
    (v := fun _ => 2) (hD _)
  obtain ⟨e₂⟩ := nonempty_homology_comp_equiv (f := f) g (corner n n)
  obtain ⟨e₃⟩ := nonempty_homology_comp_equiv (f := f)
    ((consZero n (Fin 2)).trans (raise (n + 1))) univ
  rw [corner_zero] at e
  have h : univ.map ((consZero n (Fin 2)).trans (raise (n + 1))) = (corner n n).map g := by
    rw [corner_self, map_map]
    refine congrArg univ.map (Embedding.ext fun v => funext fun i => ?_)
    induction i using Fin.cases <;> rfl
  rw [h] at e₃
  exact ⟨e₃.symm.trans (e₂.trans (e.symm.trans e₁))⟩

end FurtherProofs.SingularCube
