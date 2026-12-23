/-
Maps of chains which count monopoles on bordisms with spin-c structures.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Values

/-!
# Numbers of monopoles on bordisms

For each regular metric and perturbation on a bordism with a spin-c structure the signed numbers of
monopoles are the matrix of a map of chains.  The structure `Numbers` lists the laws of these maps.
They depend on the metric and the perturbation, but their effect on homology does not.  Some laws
hold for a good choice: a composite has long necks.

## Main definition

* `FurtherProofs.MonopoleKnot.Numbers`: the maps for all regular choices, and their laws.

## Main result

* `FurtherProofs.MonopoleKnot.Numbers.exists_values`: one choice for each bordism gives maps with
  the laws of `Values`.
-/

open scoped Manifold ContDiff
open Set Manifold
open FurtherProofs.AdmissibleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The maps of chains which count the monopoles on bordisms, and their laws. -/
structure Numbers where
  /-- The map `f` is that of some regular metric and perturbation. -/
  IsMap : ∀ {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice} {X : Bordism Y Y'}
    {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData}, X.Structure N N' →
    (Chains N →ₗ[ℤ] Chains N') → Prop
  /-- There are regular metrics and perturbations. -/
  exists_isMap : ∀ {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice}
    {X : Bordism Y Y'} {N N'} (S : X.Structure N N'), ∃ f, IsMap S f
  /-- The square of the differential is zero. -/
  boundary_comp_boundary : ∀ {m : ℕ} {Y : Fin m → FramedSlice} (N : ∀ i, (Y i).FloerData),
    boundary N ∘ₗ boundary N = 0
  /-- The maps commute with the differentials, up to the sign. -/
  boundary_comp : ∀ {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice}
    (X : Bordism Y Y'), ∃ ε : ℤˣ, ∀ {N N'} {S : X.Structure N N'} {f}, IsMap S f →
      boundary N' ∘ₗ f = ε • f ∘ₗ boundary N
  /-- Different choices have the same effect on homology. -/
  agreeOnHomology : ∀ {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice}
    {X : Bordism Y Y'} {N N'} {S : X.Structure N N'} {f g}, IsMap S f → IsMap S g →
      AgreeOnHomology (boundary N) (boundary N') f g
  /-- The map of a cylinder is the identity. -/
  agreeOnHomology_of_isCylinder : ∀ {m : ℕ} {Y : Fin m → FramedSlice} {X : Bordism Y Y} {c},
    X.IsCylinder c → ∃ ε : ℤˣ, ∀ {N} {S : X.Structure N N} {f}, IsMap S f →
      AgreeOnHomology (boundary N) (boundary N) f (ε • LinearMap.id)
  /-- Diffeomorphisms carry the choices along. -/
  exists_isMap_of_isDiffeomorphism : ∀ {m n : ℕ} {Y : Fin m → FramedSlice}
    {Y' : Fin n → FramedSlice} {X X' : Bordism Y Y'} {j}, X.IsDiffeomorphism X' j →
    ∃ ε : ℤˣ, ∀ {N N'} (S : X.Structure N N') (S' : X'.Structure N N'),
      S.bundle.AgreesAlong S'.bundle j → ∃ f, IsMap S f ∧ IsMap S' (ε • f)
  /-- On a composite with long necks the monopoles are pairs of monopoles on the parts. -/
  exists_isMap_of_isComposite : ∀ {l m n : ℕ} {Y : Fin l → FramedSlice} {Y' : Fin m → FramedSlice}
    {Y'' : Fin n → FramedSlice} {X : Bordism Y Y''} {L : Bordism Y Y'} {R : Bordism Y' Y''} {j j'},
    X.IsComposite L R j j' → ∃ ε : ℤˣ, ∀ {N N' N''} (S₁ : L.Structure N N')
      (S₂ : R.Structure N' N''), ∃ f₁ f₂, IsMap S₁ f₁ ∧ IsMap S₂ f₂ ∧
        ∃ (k : ℕ) (S : Fin k → X.Structure N N'') (f : Fin k → Chains N →ₗ[ℤ] Chains N''),
          (∀ a, (S a).IsComposedOf S₁ S₂ j j' ∧ IsMap (S a) (f a)) ∧
          (Pairwise fun a b => ¬(S a).IsEquiv (S b)) ∧ ∑ a, f a = ε • f₂ ∘ₗ f₁ ∧
          ∀ S' : X.Structure N N'', S'.IsComposedOf S₁ S₂ j j' → (∀ a, ¬S'.IsEquiv (S a)) →
            IsMap S' 0
  /-- The same if two ends of one bordism are joined, and there is one critical class `s`. -/
  exists_isMap_of_isClosure : ∀ {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice}
    {K : FramedSlice} {X : Bordism Y Y'} {L : Bordism (Fin.cons K Y) (Fin.cons K Y')}
    {R : Bordism (fun _ : Fin 1 => K) fun _ : Fin 1 => K} {j j'}, X.IsClosure L R j j' →
    ∀ {D : K.FloerData} {N N'} (s : D.CriticalClass), (∀ a, a = s) →
      ∀ (S₁ : L.Structure (consData D N) (consData D N'))
        (S₂ : R.Structure (fun _ => D) fun _ => D), ∃ f₁ f₂, IsMap S₁ f₁ ∧ IsMap S₂ f₂ ∧
          ∃ (ε : ℤˣ) (k : ℕ) (S : Fin k → X.Structure N N') (f : Fin k → Chains N →ₗ[ℤ] Chains N'),
            (∀ a, (S a).IsComposedOf S₁ S₂ j j' ∧ IsMap (S a) (f a)) ∧
            (Pairwise fun a b => ¬(S a).IsEquiv (S b)) ∧
            ∑ a, f a = (ε * f₂ (Finsupp.single (fun _ => s) 1) fun _ => s) • restrictFirst s f₁ ∧
            ∀ S' : X.Structure N N', S'.IsComposedOf S₁ S₂ j j' → (∀ a, ¬S'.IsEquiv (S a)) →
              IsMap S' 0
  /-- There are no monopoles on a long neck without critical points. -/
  isMap_zero : ∀ {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice}
    {K : FramedSlice} {X : Bordism Y Y'} {L : Bordism (Fin.cons K Y) (Fin.cons K Y')}
    {R : Bordism (fun _ : Fin 1 => K) fun _ : Fin 1 => K} {j j'}, X.IsClosure L R j j' →
    ∀ {D D' : K.FloerData}, IsEmpty D.CriticalClass ∨ IsEmpty D'.CriticalClass →
      ∀ {N N'} {S : X.Structure N N'} {S₁ : L.Structure (consData D N) (consData D' N')}
        {S₂ : R.Structure (fun _ => D') fun _ => D}, S.IsComposedOf S₁ S₂ j j' → IsMap S 0

namespace AgreeOnHomology

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] {d : Module.End ℤ A}
  {d' : Module.End ℤ B} {d'' : Module.End ℤ C} {f g h : A →ₗ[ℤ] B}

theorem symm (hfg : AgreeOnHomology d d' f g) : AgreeOnHomology d d' g f := fun a ha =>
  neg_sub (f a) (g a) ▸ neg_mem (hfg a ha)

theorem trans (hfg : AgreeOnHomology d d' f g) (hgh : AgreeOnHomology d d' g h) :
    AgreeOnHomology d d' f h := fun a ha =>
  sub_add_sub_cancel (f a) (g a) (h a) ▸ add_mem (hfg a ha) (hgh a ha)

theorem smul (hfg : AgreeOnHomology d d' f g) (c : ℤ) : AgreeOnHomology d d' (c • f) (c • g) :=
  fun a ha => by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, ← smul_sub]
    exact Submodule.smul_mem _ c (hfg a ha)

theorem sum {ι : Type*} [Fintype ι] {f g : ι → A →ₗ[ℤ] B}
    (hfg : ∀ i, AgreeOnHomology d d' (f i) (g i)) : AgreeOnHomology d d' (∑ i, f i) (∑ i, g i) :=
  fun a ha => by
    rw [LinearMap.sum_apply, LinearMap.sum_apply, ← Finset.sum_sub_distrib]
    exact sum_mem fun i _ => hfg i a ha

/-- Composites of maps which agree on homology. -/
theorem comp {f' g' : B →ₗ[ℤ] C} {ε ε' : ℤˣ} (hfg : AgreeOnHomology d d' f g)
    (hfg' : AgreeOnHomology d' d'' f' g') (hg : d' ∘ₗ g = ε • g ∘ₗ d)
    (hf' : d'' ∘ₗ f' = ε' • f' ∘ₗ d') : AgreeOnHomology d d'' (f' ∘ₗ f) (g' ∘ₗ g) := fun a ha => by
  obtain ⟨b, hb⟩ := hfg a ha
  have h1 : d' (g a) = 0 := by
    have h2 := LinearMap.congr_fun hg a
    simpa [ha, Units.smul_def] using h2
  have h2 : d'' ((ε' : ℤ) • f' b) = f' (d' b) := by
    have h3 : d'' (f' b) = (ε' : ℤ) • f' (d' b) := LinearMap.congr_fun hf' b
    rw [map_smul, h3, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  have h3 : f' (f a) - g' (g a) = f' (d' b) + (f' (g a) - g' (g a)) := by
    rw [hb, map_sub, sub_add_sub_cancel]
  exact h3 ▸ add_mem ⟨_, h2⟩ (hfg' _ h1)

/-- Maps which agree on homology agree on the homology of a complex which is mapped to the first one
and of one which is isomorphic to the second one. -/
theorem conj {A' B' : Type*} [AddCommGroup A'] [AddCommGroup B'] {e : Module.End ℤ A'}
    {e' : Module.End ℤ B'} {i : A' →ₗ[ℤ] A} {j : B' →ₗ[ℤ] B} {p : B →ₗ[ℤ] B'} {u : ℤ}
    (hfg : AgreeOnHomology d d' f g) (hi : d ∘ₗ i = u • i ∘ₗ e) (hj : d' ∘ₗ j = u • j ∘ₗ e')
    (hj' : Function.Surjective j) (hp : Function.LeftInverse p j) :
    AgreeOnHomology e e' (p ∘ₗ f ∘ₗ i) (p ∘ₗ g ∘ₗ i) := fun a ha => by
  obtain ⟨b, hb⟩ := hfg (i a) ((LinearMap.congr_fun hi a).trans (by simp [ha]))
  obtain ⟨b, rfl⟩ := hj' b
  refine ⟨u • b, ?_⟩
  have h1 : d' (j b) = j (e' (u • b)) := (LinearMap.congr_fun hj b).trans (by simp)
  rw [← hp (e' (u • b)), ← h1, hb, map_sub]
  rfl

end AgreeOnHomology

/-- Maps of free groups given by matrices which agree up to a factor along a bijection. -/
private theorem mapOfMatrix_comp_lmapDomain {α β : Type*} {e : α → β} (he : e.Bijective)
    {f : α → α → ℤ} {g : β → β → ℤ} {u : ℤ} (h : ∀ x y, g (e x) (e y) = u * f x y) :
    mapOfMatrix g ∘ₗ Finsupp.lmapDomain ℤ ℤ e = u • Finsupp.lmapDomain ℤ ℤ e ∘ₗ mapOfMatrix f := by
  refine Finsupp.lhom_ext fun x c => ?_
  have h1 := (Finsupp.domLCongr (R := ℤ) (M := ℤ) (.ofBijective e he)).toAddEquiv.map_finsum
    fun y => Finsupp.single y (f x y)
  have h2 : Finsupp.mapDomain e (∑ᶠ y, Finsupp.single y (f x y)) =
      ∑ᶠ y, Finsupp.single (e y) (f x y) := by
    simpa [Finsupp.domLCongr_apply, Finsupp.equivMapDomain_eq_mapDomain] using h1
  have h3 : ∑ᶠ y, Finsupp.single y (g (e x) y) = u • Finsupp.mapDomain e
      (∑ᶠ y, Finsupp.single y (f x y)) := by
    rw [h2, smul_finsum, ← finsum_comp_equiv (.ofBijective e he)]
    simp [h]
  simp [mapOfMatrix, h3, smul_comm c u]

section Closure

variable {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice} {K : FramedSlice}
  {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData} {D : K.FloerData} {s : D.CriticalClass}

private theorem bijective_cons (hs : ∀ a, a = s) : Function.Bijective
    (Fin.cons (α := fun i => (consData D N i).CriticalClass) s) :=
  ⟨Fin.cons_right_injective _, fun z => ⟨Fin.tail z, by
    rw [← hs (z 0)]
    exact Fin.cons_self_tail z⟩⟩

/-- The differential of one more datum with one generator. -/
private theorem boundary_consData (hs : ∀ a, a = s) (hD : D.count s s = 0) :
    boundary (consData D N) ∘ₗ Finsupp.lmapDomain ℤ ℤ
        (Fin.cons (α := fun i => (consData D N i).CriticalClass) s) =
      (paritySign (D.parity s) : ℤ) • Finsupp.lmapDomain ℤ ℤ
        (Fin.cons (α := fun i => (consData D N i).CriticalClass) s) ∘ₗ boundary N :=
  mapOfMatrix_comp_lmapDomain (bijective_cons hs) fun x y => by
    refine (familyCount_cons (C := fun i => (consData D N i).CriticalClass) _ _ s s x y).trans ?_
    rw [show (consData D N 0).count s s = 0 from hD, ite_self, zero_add]
    exact if_pos rfl

/-- One generator has no trajectories. -/
theorem count_eq_zero_of_forall_eq (hs : ∀ a, a = s)
    (h : boundary (fun _ : Fin 1 => D) ∘ₗ boundary (fun _ : Fin 1 => D) = 0) :
    D.count s s = 0 ∧ boundary (fun _ : Fin 1 => D) = 0 := by
  let _ : Unique (Fin 1 → D.CriticalClass) := ⟨⟨fun _ => s⟩, fun z => funext fun i => hs _⟩
  have h1 (x y : Fin 1 → D.CriticalClass) : familyCount (fun _ : Fin 1 => D.parity)
      (fun _ : Fin 1 => D.count) x y = D.count s s := by
    obtain rfl := Subsingleton.elim x fun _ => s
    obtain rfl := Subsingleton.elim y fun _ => s
    simp [familyCount]
  have h2 : D.count s s = 0 := by
    have h3 := DFunLike.congr_fun (LinearMap.congr_fun h (Finsupp.single (fun _ => s) 1)) fun _ => s
    simpa [boundary, mapOfMatrix_apply, h1, Finsupp.single_apply, eq_iff_true_of_subsingleton]
      using h3
  refine ⟨h2, LinearMap.ext fun v => Finsupp.ext fun y => ?_⟩
  simp [boundary, mapOfMatrix_apply, h1, h2]

end Closure

/-- **The maps of bordisms.**  One choice of a regular metric and perturbation for each bordism with
a spin-c structure gives maps with the laws of `Values`. -/
theorem Numbers.exists_values (C : Numbers) : ∃ V : Values, ∀ {m n : ℕ} {Y : Fin m → FramedSlice}
    {Y' : Fin n → FramedSlice} {X : Bordism Y Y'} {N N'} (S : X.Structure N N'),
      C.IsMap S (V.value S) := by
  have hv := fun {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice}
    {X : Bordism Y Y'} {N N'} (S : X.Structure N N') => (C.exists_isMap S).choose_spec
  refine ⟨{
    value := fun S => (C.exists_isMap S).choose
    boundary_comp_boundary := C.boundary_comp_boundary
    boundary_comp_value := fun X => ?_
    value_isCylinder := fun hc => ?_
    value_isDiffeomorphism := fun hj => ?_
    value_isComposite := fun {_ _ _ _ _ _ _ L R _ _} hj => ?_
    value_isClosure := fun hj => ?_
    value_eq_zero := fun hj _ _ hD _ _ S _ _ h =>
      C.agreeOnHomology (hv S) (C.isMap_zero hj hD h) }, hv⟩
  · obtain ⟨ε, hε⟩ := C.boundary_comp X
    exact ⟨ε, fun S => hε (hv S)⟩
  · obtain ⟨ε, hε⟩ := C.agreeOnHomology_of_isCylinder hc
    exact ⟨ε, fun S => hε (hv S)⟩
  · obtain ⟨ε, hε⟩ := C.exists_isMap_of_isDiffeomorphism hj
    refine ⟨ε, fun S S' h => ?_⟩
    obtain ⟨f, hf, hf'⟩ := hε S S' h
    have h1 := (C.agreeOnHomology hf' (hv S')).smul ε
    rw [Units.smul_def, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      one_smul] at h1
    exact (C.agreeOnHomology (hv S) hf).trans h1
  · obtain ⟨ε, hε⟩ := C.exists_isMap_of_isComposite hj
    refine ⟨ε, fun S₁ S₂ => ?_⟩
    obtain ⟨f₁, f₂, h₁, h₂, k, S, f, hS, hne, hf, h0⟩ := hε S₁ S₂
    refine ⟨k, S, fun a => (hS a).1, hne, ?_, fun S' h h' => C.agreeOnHomology (hv S') (h0 S' h h')⟩
    obtain ⟨ε₁, hε₁⟩ := C.boundary_comp L
    obtain ⟨ε₂, hε₂⟩ := C.boundary_comp R
    refine (AgreeOnHomology.sum fun a => C.agreeOnHomology (hv (S a)) (hS a).2).trans ?_
    rw [hf]
    exact ((C.agreeOnHomology h₁ (hv S₁)).comp (C.agreeOnHomology h₂ (hv S₂)) (hε₁ (hv S₁))
      (hε₂ h₂)).smul ε
  · intro _ _ _ s hs S₁ S₂
    obtain ⟨f₁, f₂, h₁, h₂, ε, k, S, f, hS, hne, hf, h0⟩ :=
      C.exists_isMap_of_isClosure hj s hs S₁ S₂
    refine ⟨ε, k, S, fun a => (hS a).1, hne, ?_, fun S' h h' =>
      C.agreeOnHomology (hv S') (h0 S' h h')⟩
    refine (AgreeOnHomology.sum fun a => C.agreeOnHomology (hv (S a)) (hS a).2).trans ?_
    obtain ⟨hD, hD'⟩ := count_eq_zero_of_forall_eq hs (C.boundary_comp_boundary _)
    have h3 := C.agreeOnHomology h₂ (hv S₂) (Finsupp.single (fun _ => s) 1) (by rw [hD']; rfl)
    rw [hD', LinearMap.range_zero, Submodule.mem_bot, sub_eq_zero] at h3
    rw [hf, h3]
    exact ((C.agreeOnHomology h₁ (hv S₁)).conj (boundary_consData hs hD) (boundary_consData hs hD)
      (Finsupp.mapDomain_surjective (bijective_cons hs).2)
      (Finsupp.leftInverse_lcomapDomain_mapDomain _ _)).smul _

end FurtherProofs.MonopoleKnot
