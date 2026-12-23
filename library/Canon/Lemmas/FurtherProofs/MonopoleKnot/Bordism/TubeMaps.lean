/-
The composites of the maps of joined tubes add up to bijections.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Composed
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Cylinders
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Homology
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Metrics
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Numbers
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.TubeJoin
import Canon.Lemmas.FurtherProofs.MonopoleKnot.CompositeSums

/-!
# The maps of joined tubes

Two bordisms `W` and `W'` arise from a cylinder by joining two tubes.  The composites of their maps
are the maps of this cylinder with a ring in the place of the tubes.  If there is one critical class
at the ends of the tubes, these maps add up to a bijection of homology, as those of the cylinder do.

## Main definitions

* `FurtherProofs.MonopoleKnot.Induces f φ`: the effect of a map of chains on homology.
* `FurtherProofs.MonopoleKnot.Bordism.HasFieldOf L D N`: the fields at the ends of the tubes.
* `FurtherProofs.MonopoleKnot.Values.AddsUp`: the maps of a bordism add up to a bijection.

## Main result

* `FurtherProofs.MonopoleKnot.Values.nonempty_compositeSum`: the composites of the maps of `W` and
  `W'` add up to bijections.
-/

open scoped Manifold ContDiff
open Set Manifold Function LinearMap

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot Bordism

section Algebra

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] {d : Module.End ℤ A}
  {d' : Module.End ℤ B} {d'' : Module.End ℤ C} {f g : A →ₗ[ℤ] B} {φ ψ : Homology d →+ Homology d'}

/-- The map `f` of chains carries cycles to cycles, and `φ` is its effect on homology. -/
def Induces (f : A →ₗ[ℤ] B) (φ : Homology d →+ Homology d') : Prop :=
  ∀ a : ker d, ∃ h : f a ∈ ker d', φ (Submodule.Quotient.mk a) = Submodule.Quotient.mk ⟨f a, h⟩

namespace Induces

theorem eq_iff (h : Induces f φ) (h' : Induces g ψ) : φ = ψ ↔ AgreeOnHomology d d' f g := by
  have h₁ (a : ker d) : φ (Submodule.Quotient.mk a) = ψ (Submodule.Quotient.mk a) ↔
      f a - g a ∈ LinearMap.range d' := by
    obtain ⟨h₂, h₃⟩ := h a
    obtain ⟨h₄, h₅⟩ := h' a
    rw [h₃, h₅, Submodule.Quotient.eq]
    rfl
  refine ⟨fun h a ha => (h₁ ⟨a, ha⟩).1 (h ▸ rfl), fun h => AddMonoidHom.ext fun x => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact (h₁ a).2 (h a a.2)

theorem zero : Induces (0 : A →ₗ[ℤ] B) (0 : Homology d →+ Homology d') := fun _ =>
  ⟨map_zero d', rfl⟩

theorem id : Induces LinearMap.id (AddMonoidHom.id (Homology d)) := fun a => ⟨a.2, rfl⟩

theorem smul (h : Induces f φ) (c : ℤ) : Induces (c • f) (c • φ) := fun a => by
  obtain ⟨h₁, h₂⟩ := h a
  exact ⟨Submodule.smul_mem _ c h₁, congrArg (c • ·) h₂⟩

theorem sum {ι : Type*} {s : Finset ι} {f : ι → A →ₗ[ℤ] B} {φ : ι → Homology d →+ Homology d'}
    (h : ∀ i ∈ s, Induces (f i) (φ i)) : Induces (∑ i ∈ s, f i) (∑ i ∈ s, φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    intro a
    obtain ⟨h₁, h₂⟩ := h i (Finset.mem_insert_self i s) a
    obtain ⟨h₃, h₄⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj)) a
    exact ⟨add_mem h₁ h₃, congrArg₂ (· + ·) h₂ h₄⟩

theorem comp {f' : B →ₗ[ℤ] C} {φ' : Homology d' →+ Homology d''} (h' : Induces f' φ')
    (h : Induces f φ) : Induces (f' ∘ₗ f) (φ'.comp φ) := fun a => by
  obtain ⟨h₁, h₂⟩ := h a
  obtain ⟨h₃, h₄⟩ := h' ⟨f a, h₁⟩
  exact ⟨h₃, (congrArg φ' h₂).trans h₄⟩

end Induces

/-- A map with a multiple which is the identity up to the sign is bijective. -/
theorem bijective_of_smul_eq {φ : A →+ A} {r : ℤ} {ε : ℤˣ}
    (h : r • φ = (ε : ℤ) • AddMonoidHom.id A) : Bijective φ := by
  have h₁ (a : A) : r • φ a = (ε : ℤ) • a := DFunLike.congr_fun h a
  have h₂ (a : A) : (ε : ℤ) • (ε : ℤ) • a = a := by
    rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  refine ⟨(injective_iff_map_eq_zero φ).2 fun a ha => ?_, fun a => ⟨(ε : ℤ) • r • a, ?_⟩⟩
  · rw [← h₂ a, ← h₁ a, ha, smul_zero, smul_zero]
  · rw [map_zsmul, map_zsmul, h₁, h₂]

end Algebra

namespace Bordism

/-- Structures on `L` with the data `N` at the other incoming ends have the field of `D`, or that of
data without critical points, at the first ends. -/
def HasFieldOf {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice} {K : FramedSlice}
    (L : Bordism (Fin.cons K Y) (Fin.cons K Y')) (D : K.FloerData) (N : ∀ i, (Y i).FloerData) :
    Prop :=
  ∀ S : SpincStructure L.frame,
    (∀ i, S.bundle.HasField (Y := Y i) (L.incoming i.succ).map (N i).field) →
    ∀ v, S.bundle.HasField (Y := K) (L.outgoing 0).map v ∨
        S.bundle.HasField (Y := K) (L.incoming 0).map v →
      SmoothEulerStructure.Homologous (𝓡 3) v D.field ∨ ∃ D' : K.FloerData,
        SmoothEulerStructure.Homologous (𝓡 3) v D'.field ∧ IsEmpty D'.CriticalClass

section Closure

variable {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice} {K : FramedSlice}
  {X : Bordism Y Y'} {L : Bordism (Fin.cons K Y) (Fin.cons K Y')}
  {R : Bordism (fun _ : Fin 1 => K) fun _ : Fin 1 => K} {l l'} (h : X.IsClosure L R l l')
include h

/-- A structure on a closure is that of data at the necks, or its map is zero. -/
theorem IsClosure.agreeOnHomology_zero_or (V : Values) {D : K.FloerData} {N : ∀ i, (Y i).FloerData}
    {N' : ∀ i, (Y' i).FloerData} (hL : L.HasFieldOf D N) (S : X.Structure N N') :
    AgreeOnHomology (boundary N) (boundary N') (V.value S) 0 ∨
      ∃ (S₁ : L.Structure (consData D N) (consData D N'))
        (S₂ : R.Structure (fun _ => D) fun _ => D), S.IsComposedOf S₁ S₂ l l' := by
  obtain ⟨D₁, D₂, h₁ | h₁, h₂ | h₂, S₁, S₂, hS⟩ := h.exists_isComposedOf_of_forall
    (P := fun D' => IsEmpty D'.CriticalClass ∨ D' = D) (fun S' hS' v hv => (hL S' hS' v hv).elim
      (fun hv => ⟨D, hv, .inr rfl⟩) fun ⟨D', hv, hD'⟩ => ⟨D', hv, .inl hD'⟩) S
  · exact .inl (V.value_eq_zero h (.inl h₁) hS)
  · exact .inl (V.value_eq_zero h (.inl h₁) hS)
  · exact .inl (V.value_eq_zero h (.inr h₂) hS)
  · subst h₁ h₂
    exact .inr ⟨S₁, S₂, hS⟩

end Closure

section Composite

variable {l m n : ℕ} {Y : Fin l → FramedSlice} {Y' : Fin m → FramedSlice}
  {Y'' : Fin n → FramedSlice} {X : Bordism Y Y''} {L : Bordism Y Y'} {R : Bordism Y' Y''} {j j'}
  (h : X.IsComposite L R j j')
include h

/-- The field of a structure at an incoming end is that of its restriction. -/
theorem IsComposite.hasField_incoming {S : SpincStructure X.frame} {S₁ : SpincStructure L.frame} {g}
    (hg : S₁.bundle.IsIso S.bundle j g) (i : Fin l) {v : (y : (Y i).Slice) → TangentSpace (𝓡 3) y}
    (hv : S.bundle.HasField (X.incoming i).map v) : S₁.bundle.HasField (L.incoming i).map v := by
  obtain ⟨r, hr⟩ := h.exists_hasNecks
  exact hr.hasField_of_disjoint hg (fun k => L.isEndSystem.disjoint (i := .inl i) (j := .inr k)
    (by simp)) (fun p hp => h.incoming i p (by linarith)) hv

/-- Restrictions of one structure have homologous fields at the ends which are joined. -/
theorem IsComposite.homologous {S : SpincStructure X.frame} {S₁ S₂ : SpincStructure L.frame}
    (h₁ : ∃ g, S₁.bundle.IsIso S.bundle j g) (h₂ : ∃ g, S₂.bundle.IsIso S.bundle j g) (k : Fin m)
    {v w : (y : (Y' k).Slice) → TangentSpace (𝓡 3) y}
    (hv : S₁.bundle.HasField (L.outgoing k).map v) (hw : S₂.bundle.HasField (L.outgoing k).map w) :
    SmoothEulerStructure.Homologous (𝓡 3) v w := by
  obtain ⟨r, hr⟩ := h.exists_hasNecks
  obtain ⟨g, hg⟩ := hr.exists_isIso_refl h₁ h₂
  refine (hv.of_isIso hg fun p hp => ⟨hp, trivial, rfl⟩).homologous hw (nonempty_Ioi (a := 0))
    (Set.ext fun p => ((L.outgoing k).mem_source_map p).trans (by simp))

end Composite

/-- Composites of isomorphic structures. -/
theorem Structure.IsComposedOf.congr {m n a b c d : ℕ} {Y : Fin m → FramedSlice}
    {Y' : Fin n → FramedSlice} {Y₁ : Fin a → FramedSlice} {Y₁' : Fin b → FramedSlice}
    {Y₂ : Fin c → FramedSlice} {Y₂' : Fin d → FramedSlice} {X : Bordism Y Y'} {L : Bordism Y₁ Y₁'}
    {R : Bordism Y₂ Y₂'} {N N' N₁ N₁' N₂ N₂'} {j j'} {S S' : X.Structure N N'}
    {S₁ S₁' : L.Structure N₁ N₁'} {S₂ S₂' : R.Structure N₂ N₂'} (h : S.IsComposedOf S₁ S₂ j j')
    (hS : S.IsEquiv S') (h₁ : S₁.IsEquiv S₁') (h₂ : S₂.IsEquiv S₂') :
    S'.IsComposedOf S₁' S₂' j j' := by
  obtain ⟨⟨g, hg⟩, g', hg'⟩ := h
  obtain ⟨f, hf⟩ := hS
  obtain ⟨f₁, h₁⟩ := h₁
  obtain ⟨f₂, h₂⟩ := h₂
  exact ⟨⟨_, by simpa using h₁.symm.trans (hg.trans hf)⟩, _, by
    simpa using h₂.symm.trans (hg'.trans hf)⟩

end Bordism

namespace Values

variable (V : Values) {m n : ℕ} {Y : Fin m → FramedSlice} {K : FramedSlice} {D : K.FloerData}
  {s : D.CriticalClass}

theorem induces_onHomology {Y' : Fin n → FramedSlice} {X : Bordism Y Y'} {N N'}
    (S : X.Structure N N') : Induces (V.value S) (V.onHomology (Quotient.mk _ S)) := fun a => by
  obtain ⟨ε, h⟩ := V.boundary_comp_value X
  have h₁ : V.value S a ∈ ker (boundary N') := by
    simpa [mem_ker.1 a.2] using LinearMap.congr_fun (h S) a
  exact ⟨h₁, rfl⟩

/-- The value of a cylinder on the only critical class. -/
theorem exists_value_single (hs : ∀ a, a = s) {R : Bordism (fun _ : Fin 1 => K) fun _ : Fin 1 => K}
    {c} (hR : R.IsCylinder c) (S : R.Structure (fun _ => D) fun _ => D) :
    ∃ ε : ℤˣ, V.value S (Finsupp.single (fun _ => s) 1) (fun _ => s) = ε := by
  obtain ⟨ε, h⟩ := V.value_isCylinder hR
  have h₀ := (count_eq_zero_of_forall_eq hs (V.boundary_comp_boundary _)).2
  have h₁ := h S (Finsupp.single (fun _ => s) 1) (by rw [h₀]; rfl)
  rw [h₀, LinearMap.range_zero, Submodule.mem_bot, sub_eq_zero] at h₁
  refine ⟨ε, h₁ ▸ ?_⟩
  simp [Units.smul_def]

variable {A : Type} {N : A → ∀ i, (Y i).FloerData}

/-- The maps of the structures on `X` which have the data `N a` at the incoming ends and some `N b`
at the outgoing ones add up to a bijection of homology. -/
structure AddsUp (X : Bordism Y Y) (N : A → ∀ i, (Y i).FloerData) (a : A) : Prop where
  agreeOnHomology_zero : ∀ b (S : X.Structure (N a) (N b)), b ≠ a →
    AgreeOnHomology (boundary (N a)) (boundary (N b)) (V.value S) 0
  exists_sum : ∃ (k : ℕ) (S : Fin k → X.Structure (N a) (N a)),
    (Pairwise fun i j => ¬(S i).IsEquiv (S j)) ∧
    (∀ S' : X.Structure (N a) (N a), (∀ i, ¬S'.IsEquiv (S i)) →
      AgreeOnHomology (boundary (N a)) (boundary (N a)) (V.value S') 0) ∧
    ∃ (r : ℤ) (ε : ℤˣ), AgreeOnHomology (boundary (N a)) (boundary (N a)) (r • ∑ i, V.value (S i))
      ((ε : ℤ) • LinearMap.id)

variable {X C : Bordism Y Y} {L : Bordism (Fin.cons K Y) (Fin.cons K Y)}
  {R : Bordism (fun _ : Fin 1 => K) fun _ : Fin 1 => K} {l l'}

/-- What the cylinder tells about the structures on the rest without the tubes. -/
theorem exists_smul_restrictFirst {c f} (hX : X.IsCylinder c) (hC : C.IsClosure L R l l')
    (hf : X.IsDiffeomorphism C f) (hs : ∀ a, a = s)
    (hN : ∀ a b, (∀ i, SmoothEulerStructure.Homologous (𝓡 3) (N a i).field (N b i).field) → a = b)
    {a : A} (hL : L.HasFieldOf D (N a)) :
    AgreeOnHomology (boundary (N a)) (boundary (N a)) LinearMap.id 0 ∨
      (∀ b, Nonempty (L.Structure (consData D (N a)) (consData D (N b))) → b = a) ∧
      (∀ S S' : L.Structure (consData D (N a)) (consData D (N a)), S.IsEquiv S') ∧
      ∃ (S : L.Structure (consData D (N a)) (consData D (N a))) (r : ℤ) (ε : ℤˣ),
        AgreeOnHomology (boundary (N a)) (boundary (N a)) (r • restrictFirst s (V.value S))
          ((ε : ℤ) • LinearMap.id) := by
  have h₁ (b) (S : C.Structure (N a) (N b)) : b = a := by
    obtain ⟨F, -⟩ := hf.exists_structure (N a) (N b)
    exact (hN a b fun i => hX.homologous (F S) i).symm
  have h₂ (S S' : C.Structure (N a) (N a)) : S.IsEquiv S' := by
    obtain ⟨F, -, h, -⟩ := hf.exists_structure (N a) (N a)
    exact (h S S').1 (hX.isEquiv _ _)
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, ∀ S : C.Structure (N a) (N a), AgreeOnHomology (boundary (N a))
      (boundary (N a)) (V.value S) ((ε : ℤ) • LinearMap.id) := by
    obtain ⟨F, h, -, -⟩ := hf.exists_structure (N a) (N a)
    obtain ⟨ε₁, h₃⟩ := V.value_isCylinder hX
    obtain ⟨ε₂, h₄⟩ := V.value_isDiffeomorphism hf
    refine ⟨ε₂ * ε₁, fun S => ?_⟩
    have h₅ := ((h₄ (F S) S (h S)).symm.trans (h₃ (F S))).smul ε₂
    rw [Units.smul_def, Units.smul_def, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, one_smul] at h₅
    exact h₅
  obtain ⟨T⟩ : Nonempty (C.Structure (N a) (N a)) := by
    obtain ⟨F, -, -, h⟩ := hf.exists_structure (N a) (N a)
    obtain ⟨S⟩ := hX.nonempty_structure (N a)
    exact ⟨(h S).choose⟩
  have h0 (h : AgreeOnHomology (boundary (N a)) (boundary (N a)) (V.value T) 0) :
      AgreeOnHomology (boundary (N a)) (boundary (N a)) LinearMap.id 0 := by
    have h₃ := ((hε T).symm.trans h).smul ε
    rwa [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul, smul_zero] at h₃
  rcases hC.agreeOnHomology_zero_or V hL T with h | ⟨S₁, S₂, hT⟩
  · exact .inl (h0 h)
  obtain ⟨ε', k, S, -, hne, hsum, h₃⟩ := V.value_isClosure hC s hs S₁ S₂
  rcases isEmpty_or_nonempty (Fin k) with hk | ⟨⟨i⟩⟩
  · exact .inl (h0 (h₃ T hT fun i => hk.elim i))
  have hk : Subsingleton (Fin k) := ⟨fun i j => by_contra fun hij => hne hij (h₂ _ _)⟩
  refine .inr ⟨fun b ⟨S'⟩ => ?_, fun S S' => ?_, S₁, _, ε, hsum.symm.trans ?_⟩
  · obtain ⟨T', -⟩ := hC.exists_structure S' S₂
    exact h₁ b T'
  · obtain ⟨T₁, h₄⟩ := hC.exists_structure S S₂
    obtain ⟨T₂, h₅⟩ := hC.exists_structure S' S₂
    exact (hC.isEquiv (h₄.congr (h₂ T₁ T₂) (Structure.isEquiv_equivalence.refl S)
      (Structure.isEquiv_equivalence.refl S₂)) h₅).1
  · rw [Fintype.sum_subsingleton _ i]
    exact hε (S i)

/-- The maps of the structures on a cylinder with a ring in the place of the tubes add up. -/
theorem addsUp_of_isClosure {X₁ C₁ : Bordism Y Y} {R₁ : Bordism (fun _ : Fin 1 => K) fun _ => K}
    {c₁ f₁ l₁ l₁'} (hX₁ : X₁.IsCylinder c₁) (hC₁ : C₁.IsClosure L R₁ l₁ l₁')
    (hf₁ : X₁.IsDiffeomorphism C₁ f₁) (hs : ∀ a, a = s)
    (hN : ∀ a b, (∀ i, SmoothEulerStructure.Homologous (𝓡 3) (N a i).field (N b i).field) → a = b)
    {a : A} (hL : L.HasFieldOf D (N a)) {c} (hR : R.IsCylinder c) (hC : C.IsClosure L R l l') :
    V.AddsUp C N a := by
  rcases V.exists_smul_restrictFirst hX₁ hC₁ hf₁ hs hN hL with h | ⟨h₁, h₂, S₀, r, ε, h₃⟩
  · have h₁ (b) (S : C.Structure (N a) (N b)) :
        AgreeOnHomology (boundary (N a)) (boundary (N b)) (V.value S) 0 := fun x hx => by
      obtain ⟨y, hy⟩ := h x hx
      obtain ⟨ε, hε⟩ := V.boundary_comp_value C
      have h₂ : boundary (N b) (V.value S y) = (ε : ℤ) • V.value S (boundary (N a) y) :=
        LinearMap.congr_fun (hε S) y
      refine ⟨(ε : ℤ) • V.value S y, ?_⟩
      rw [map_smul, h₂, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul, hy]
      simp
    exact ⟨fun b S _ => h₁ b S, 0, Fin.elim0, fun i => i.elim0, fun S _ => h₁ a S, 0, 1, by
      simpa using h.symm⟩
  · obtain ⟨u⟩ := hR.nonempty_structure fun _ => D
    obtain ⟨ε', k, S, -, hne, hsum, h₅⟩ := V.value_isClosure hC s hs S₀ u
    obtain ⟨ε'', hu⟩ := V.exists_value_single hs hR u
    refine ⟨fun b S hb => (hC.agreeOnHomology_zero_or V hL S).resolve_right fun ⟨S₁, _⟩ =>
      hb (h₁ b ⟨S₁⟩), k, S, hne, fun S' hS' => ?_, r, ε' * ε'' * ε, ?_⟩
    · rcases hC.agreeOnHomology_zero_or V hL S' with h | ⟨S₁, S₂, h⟩
      · exact h
      · exact h₅ S' (h.congr (Structure.isEquiv_equivalence.refl S') (h₂ _ _) (hR.isEquiv _ _)) hS'
    · refine (hsum.smul r).trans ?_
      have h₆ := h₃.smul (ε' * ε'')
      rwa [smul_comm, smul_smul _ (ε : ℤ), ← Units.val_mul, ← Units.val_mul, Units.val_mul, ← hu]
        at h₆

variable {V}

/-- Diffeomorphic bordisms have the same maps. -/
theorem AddsUp.of_isDiffeomorphism {a : A} (h : V.AddsUp C N a) {f} (hf : X.IsDiffeomorphism C f) :
    V.AddsUp X N a := by
  obtain ⟨ε, hε⟩ := V.value_isDiffeomorphism hf
  have h₀ {b} {F : C.Structure (N a) (N b) → X.Structure (N a) (N b)}
      (hF : ∀ S, (F S).bundle.AgreesAlong S.bundle f) {S : X.Structure (N a) (N b)} {S'}
      (hS : S.IsEquiv (F S'))
      (h' : AgreeOnHomology (boundary (N a)) (boundary (N b)) (V.value S') 0) :
      AgreeOnHomology (boundary (N a)) (boundary (N b)) (V.value S) 0 := by
    refine (V.agreeOnHomology_of_isEquiv hS).trans ((hε _ _ (hF S')).trans ?_)
    rw [← smul_zero (ε : ℤ)]
    exact h'.smul ε
  refine ⟨fun b S hb => ?_, ?_⟩
  · obtain ⟨F, hF, -, h₁⟩ := hf.exists_structure (N a) (N b)
    obtain ⟨S', hS'⟩ := h₁ S
    exact h₀ hF hS' (h.agreeOnHomology_zero b S' hb)
  · obtain ⟨k, S, hne, h₁, r, ε', h₂⟩ := h.exists_sum
    obtain ⟨F, hF, hF', h₃⟩ := hf.exists_structure (N a) (N a)
    refine ⟨k, fun i => F (S i), fun i j hij h => hne hij ((hF' _ _).1 h), fun T hT => ?_, r,
      ε * ε', ?_⟩
    · obtain ⟨T', hT'⟩ := h₃ T
      exact h₀ hF hT' (h₁ T' fun i hi => hT i
        (Structure.isEquiv_equivalence.trans hT' ((hF' _ _).2 hi)))
    · have h₄ := (AgreeOnHomology.sum fun i => hε _ _ (hF (S i))).smul r
      rw [← Finset.smul_sum, smul_comm] at h₄
      refine h₄.trans ?_
      rw [Units.val_mul, mul_smul]
      exact h₂.smul ε

variable (V)

/-- **The composites of the maps of joined tubes** add up to bijections. -/
theorem nonempty_compositeSum {m n : ℕ} {Y : Fin m → FramedSlice}
    {Y' : Fin n → FramedSlice} {K : FramedSlice} {W : Bordism Y Y'} {W' : Bordism Y' Y}
    {L : Bordism (Fin.cons K Y) (Fin.cons K Y)} (h : Bordism.IsTubeJoin W W' L) {D : K.FloerData}
    {s : D.CriticalClass} (hs : ∀ a, a = s) {A B : Type} {N : A → ∀ i, (Y i).FloerData}
    {M : B → ∀ i, (Y' i).FloerData}
    (hN : ∀ a b, (∀ i, SmoothEulerStructure.Homologous (𝓡 3) (N a i).field (N b i).field) → a = b)
    (hM : ∀ a b, (∀ i, SmoothEulerStructure.Homologous (𝓡 3) (M a i).field (M b i).field) → a = b)
    (hW : ∀ a (S : SpincStructure W.frame),
      (∀ i, S.bundle.HasField (W.incoming i).map (N a i).field) →
        ∃ b, ∀ i, S.bundle.HasField (W.outgoing i).map (M b i).field)
    (hL : ∀ a (S : SpincStructure L.frame),
      (∀ i, S.bundle.HasField (Y := Y i) (L.incoming i.succ).map (N a i).field) →
      ∀ v, S.bundle.HasField (Y := K) (L.outgoing 0).map v ∨
          S.bundle.HasField (Y := K) (L.incoming 0).map v →
        SmoothEulerStructure.Homologous (𝓡 3) v D.field ∨ ∃ D' : K.FloerData,
          SmoothEulerStructure.Homologous (𝓡 3) v D'.field ∧ IsEmpty D'.CriticalClass) :
    Nonempty (CompositeSum (fun a b (t : W.Classes (N a) (M b)) => V.onHomology t)
      fun b a (t : W'.Classes (M b) (N a)) => V.onHomology t) := by
  obtain ⟨X, C, R, j, j', l, l', f, c, hX, hC, hf, hR⟩ := h.exists_composite
  obtain ⟨X₁, C₁, R₁, l₁, l₁', f₁, c₁, hX₁, hC₁, hf₁⟩ := h.exists_cylinder
  have hsum (a : A) : V.AddsUp X N a :=
    (V.addsUp_of_isClosure hX₁ hC₁ hf₁ hs hN (hL a) hR hC).of_isDiffeomorphism hf
  let P (a a' : A) (x : X.Classes (N a) (N a'))
      (p : Σ b, W.Classes (N a) (M b) × W'.Classes (M b) (N a')) : Prop :=
    ∃ (b : B) (S : X.Structure (N a) (N a')) (S₁ : W.Structure (N a) (M b))
      (S₂ : W'.Structure (M b) (N a')), Quotient.mk _ S = x ∧
        (⟨b, Quotient.mk _ S₁, Quotient.mk _ S₂⟩ : Σ b, W.Classes (N a) (M b) ×
          W'.Classes (M b) (N a')) = p ∧ S.IsComposedOf S₁ S₂ j j'
  have hP (a a') (x : X.Classes (N a) (N a')) : ∃ p, P a a' x p := by
    obtain ⟨S, rfl⟩ := Quotient.exists_rep x
    obtain ⟨S₁, -, ⟨g, hg⟩, -⟩ := hX.exists_isIso S.toSpincStructure
    obtain ⟨b, hb⟩ := hW a S₁ fun i => hX.hasField_incoming hg i (S.incoming i)
    obtain ⟨T₁, T₂, hT⟩ := hX.exists_isComposedOf (N' := M b) S fun k =>
      (hb k).of_isIso hg fun p hp => ⟨hp.1, hp.2, rfl⟩
    exact ⟨_, b, S, T₁, T₂, rfl, rfl, hT⟩
  have hP' {a a'} {x : X.Classes (N a) (N a')} {p q} (hp : P a a' x p) (hq : P a a' x q) :
      p = q := by
    obtain ⟨b, S, S₁, S₂, rfl, rfl, h₁⟩ := hp
    obtain ⟨b', S', S₁', S₂', hS, rfl, h₂⟩ := hq
    have h₂ := h₂.congr (Quotient.exact hS) (Structure.isEquiv_equivalence.refl _)
      (Structure.isEquiv_equivalence.refl _)
    obtain rfl : b = b' := hM b b' fun k =>
      hX.homologous h₁.1 h₂.1 k (S₁.outgoing k) (S₁'.outgoing k)
    obtain ⟨h₃, h₄⟩ := hX.isEquiv h₁ h₂
    exact congrArg₂ (fun t t' => (⟨b, t, t'⟩ : Σ b, W.Classes (N a) (M b) ×
      W'.Classes (M b) (N a'))) (Quotient.sound h₃) (Quotient.sound h₄)
  choose pair hpair using hP
  have h0 {a a'} {S : X.Structure (N a) (N a')}
      (h : AgreeOnHomology (boundary (N a)) (boundary (N a')) (V.value S) 0) :
      V.onHomology (Quotient.mk _ S) = 0 :=
    ((V.induces_onHomology S).eq_iff .zero).2 h
  have hemb {a a'} {k : ℕ} {S : Fin k → X.Structure (N a) (N a')}
      (hne : Pairwise fun i j => ¬(S i).IsEquiv (S j)) :
      Injective fun i => (Quotient.mk _ (S i) : X.Classes (N a) (N a')) := fun i j h =>
    by_contra fun hij => hne hij (Quotient.exact h)
  refine ⟨{
    Index := fun a a' => X.Classes (N a) (N a')
    map := fun a a' x => V.onHomology x
    pair := pair
    exists_comp_eq := ?_
    map_eq_zero := fun a a' ha x => ?_
    exists_bijective := fun a => ?_ }⟩
  · obtain ⟨ε, hε⟩ := V.value_isComposite hX
    refine ⟨ε, fun a b a' t t' => ?_⟩
    obtain ⟨S₁, rfl⟩ := Quotient.exists_rep t
    obtain ⟨S₂, rfl⟩ := Quotient.exists_rep t'
    obtain ⟨k, S, hS, hne, h₁, h₂⟩ := hε S₁ S₂
    refine ⟨Finset.univ.map ⟨_, hemb hne⟩, fun x hx => ?_, fun x hx hx' => ?_, ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hx
      exact hP' (hpair a a' _) ⟨b, S i, S₁, S₂, rfl, rfl, hS i⟩
    · obtain ⟨b', T, T₁, T₂, rfl, h₃, hT⟩ := hpair a a' x
      obtain ⟨rfl, h₄⟩ := Sigma.mk.inj (h₃.trans hx')
      obtain ⟨h₅, h₆⟩ := Prod.mk.inj (eq_of_heq h₄)
      exact h0 (h₂ T (hT.congr (Structure.isEquiv_equivalence.refl T) (Quotient.exact h₅)
        (Quotient.exact h₆)) fun i hi => hx (Finset.mem_map.2 ⟨i, Finset.mem_univ i,
          (Quotient.sound hi).symm⟩))
    · rw [Finset.sum_map]
      refine (((V.induces_onHomology S₂).comp (V.induces_onHomology S₁)).eq_iff
        ((Induces.sum fun i _ => V.induces_onHomology (S i)).smul ε)).2 ?_
      have h₃ := (h₁.smul ε).symm
      rwa [Units.smul_def, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
        one_smul] at h₃
  · obtain ⟨S, rfl⟩ := Quotient.exists_rep x
    exact h0 ((hsum a).agreeOnHomology_zero a' S ha)
  · obtain ⟨k, S, hne, h₁, r, ε, h₂⟩ := (hsum a).exists_sum
    refine ⟨Finset.univ.map ⟨_, hemb hne⟩, fun x hx => ?_, ?_⟩
    · obtain ⟨T, rfl⟩ := Quotient.exists_rep x
      exact h0 (h₁ T fun i hi => hx (Finset.mem_map.2 ⟨i, Finset.mem_univ i,
        (Quotient.sound hi).symm⟩))
    · rw [Finset.sum_map, ← AddMonoidHom.coe_finsetSum]
      exact bijective_of_smul_eq ((((Induces.sum fun i _ =>
        V.induces_onHomology (S i)).smul r).eq_iff (Induces.id.smul ε)).2 h₂)

end Values

end FurtherProofs.MonopoleKnot
