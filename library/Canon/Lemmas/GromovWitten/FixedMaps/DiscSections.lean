/-
Sections of the pulled back tangent bundle whose values at the discs lie in a line.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.ClassFibres

/-!
# Sections with given values at the discs

Discs are joined to the domain of a fixed stable map `f` at marked points.  The deformations of a
disc move its centre along one line in the tangent space of the resolved conifold `X`.  So the
deformations of the map with discs give sections of `f^*TX` with values in this line at the discs.
We show that these sections form a torus bundle.

## Main definitions

* `GromovWitten.FixedMaps.StableMap.discValue`: the value of a section at a disc.
* `GromovWitten.FixedMaps.StableMap.centredSections`: the sections with values in a space `V` at the
  discs.
* `GromovWitten.FixedMaps.NaturalRepresentation.centredSections`: these spaces for all maps.

## Main result

* `GromovWitten.FixedMaps.exists_hasFibres_centredSections`
-/

open Filter Function Set Topology GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}

/-- A marked point lies at its vertex. -/
theorem IsAssembly.mark_mem_vertexSet {N : Fin a ⊕ Fin b → ℕ}
    {C : ∀ v, StableNodalCurve (Γ.genus v) (N v)} {f : StableMap g (h + n) d}
    {i : ∀ v, (C v).carrier → f.curve.carrier} {j : Fin e → OnePoint ℂ → f.curve.carrier}
    (hA : IsAssembly Γ m C f i j) (y : Fin (h + n)) :
    f.curve.mark y ∈ vertexSet Γ m i j (slotVertex Γ m (.inr y)) := by
  by_cases hv : IsPoint Γ m (slotVertex Γ m (.inr y))
  · obtain ⟨s, hs⟩ := hA.exists_slotVertex_eq hv
    exact .inr ⟨s, hs, (hA.mark_cover y s hs.symm (hs ▸ hv)).symm⟩
  · obtain ⟨z, hz, hs⟩ := exists_getElem?_slots (Γ := Γ) (m := m) (.inr y)
    rw [hA.length_slots _ hv] at hz
    exact .inl ⟨hv, _, (hA.mark_curve _ ⟨z, hz⟩ y hv hs).symm⟩

/-- A graph without edges has one vertex. -/
theorem vertex_eq (he : e = 0) (Γ : FixedGraph g d h a b e) (v w : Fin a ⊕ Fin b) : v = w := by
  by_contra hvw
  obtain ⟨p⟩ := Γ.connected.preconnected v w
  cases p with
  | nil => exact hvw rfl
  | cons hadj _ =>
    obtain ⟨-, ⟨l, -⟩ | ⟨l, -⟩⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hadj
    all_goals exact (he ▸ l).elim0

namespace StableMap

variable (F : StableMap g (h + n) d)

/-- The **value at a disc** of a section of `F^*TX`, in the coordinates of the disc: the discs are
joined to the domain at the first `h` marked points. -/
def discValue (j : Fin h) :
    (∀ i : Fin 3, lineSections F.curve.node F.toFun (lineDegree i)) →ₗ[ℂ] Fin 3 → ℂ where
  toFun σ i := (σ i.rev).1 false (F.curve.mark (j.castAdd n))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The sections of `F^*TX` **with values in `V` at the discs**. -/
def centredSections (V : Submodule ℂ (Fin 3 → ℂ)) :
    Submodule ℂ (∀ i : Fin 3, lineSections F.curve.node F.toFun (lineDegree i)) :=
  ⨅ j : Fin h, V.comap (F.discValue j)

variable {F} in
theorem mem_centredSections {V : Submodule ℂ (Fin 3 → ℂ)}
    {σ : ∀ i : Fin 3, lineSections F.curve.node F.toFun (lineDegree i)} :
    σ ∈ F.centredSections V ↔ ∀ j : Fin h, F.discValue j σ ∈ V :=
  Submodule.mem_iInf _

end StableMap

theorem AssembledMap.discValue_eq (A : AssembledMap Γ m) (j : Fin h)
    (σ : ∀ i : Fin 3, lineSections A.map.curve.node A.map.toFun (lineDegree i)) (i : Fin 3) :
    A.map.discValue j σ i = A.isAssembly.sectionValue _ (.inl (Γ.leg j)) (σ i.rev) := by
  have h1 := A.isAssembly.mark_mem_vertexSet (j.castAdd n)
  have h2 : slotVertex Γ m (.inr (j.castAdd n)) = .inl (Γ.leg j) := by simp [slotVertex]
  rw [h2] at h1
  exact (A.isAssembly.sectionValue_eq (σ i.rev) h1).symm

namespace NaturalRepresentation

variable (Γ m)

theorem discValue_action (t : ℂ) (α : Fin 3 → ℂ) (A : AssembledMap Γ m) (j : Fin h)
    (σ : (tangentSections Γ m t α).space A) (i : Fin 3) :
    A.map.discValue j ((tangentSections Γ m t α).action A σ) i =
      α i.rev * A.map.discValue j σ i := by
  refine (A.discValue_eq j _ i).trans (Eq.trans ?_ (congrArg (_ * ·) (A.discValue_eq j σ i)).symm)
  exact A.isAssembly.sectionValue_sectionAction (A.isTorusField t) (α i.rev) (σ i.rev) _

theorem discValue_map (t : ℂ) (α : Fin 3 → ℂ) {A A' : AssembledMap Γ m} (I : A.Iso A') (j : Fin h)
    (σ : (tangentSections Γ m t α).space A) :
    A'.map.discValue j ((tangentSections Γ m t α).map I σ) = A.map.discValue j σ :=
  funext fun i => congrArg ((σ i.rev).1 false) (I.symm.isIso.2.1 _)

/-- The sections of `f^*TX` **with values in `V` at the discs**, for a space `V` that the torus
preserves. -/
def centredSections (t : ℂ) (α : Fin 3 → ℂ) (V : Submodule ℂ (Fin 3 → ℂ))
    (hV : ∀ v ∈ V, (fun i => α i.rev * v i) ∈ V) : NaturalRepresentation Γ m where
  space A := A.map.centredSections V
  action A := ((tangentSections Γ m t α).action A).restrict fun σ hσ =>
    StableMap.mem_centredSections.2 fun j =>
      funext (discValue_action Γ m t α A j σ) ▸ hV _ (StableMap.mem_centredSections.1 hσ j)
  map I := ((tangentSections Γ m t α).map I).restrict fun σ hσ =>
    StableMap.mem_centredSections.2 fun j =>
      discValue_map Γ m t α I j σ ▸ StableMap.mem_centredSections.1 hσ j
  map_action I σ := Subtype.ext ((tangentSections Γ m t α).map_action I σ.1)
  TendsTo h σ σ₀ := (tangentSections Γ m t α).TendsTo h (fun k => (σ k).1) σ₀.1

end NaturalRepresentation

variable (Γ m)

/-- If the map is constant, the sections with values in a line `ℂ v` at the discs are the constant
sections with values in this line. -/
theorem hasFibres_centredSections_of_eq_zero (he : e = 0) (h0 : 0 < h) {t w : ℂ} {α : Fin 3 → ℂ}
    {v : Fin 3 → ℂ} (hv : v ≠ 0) (hw : ∀ i, α i.rev * v i = w * v i) (hV) :
    (.line (.inl (Γ.leg ⟨0, h0⟩)) w :
      TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m)).HasFibres
        (.centredSections Γ m t α (ℂ ∙ v) hV) := by
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 hv
  let φ (A : AssembledMap Γ m) :
      (NaturalRepresentation.centredSections Γ m t α (ℂ ∙ v) hV).space A →ₗ[ℂ] ℂ :=
    (v i₀)⁻¹ • LinearMap.proj i₀ ∘ₗ A.map.discValue ⟨0, h0⟩ ∘ₗ Submodule.subtype _
  have h1 (A) (σ : (NaturalRepresentation.centredSections Γ m t α (ℂ ∙ v) hV).space A) :
      A.map.discValue ⟨0, h0⟩ σ.1 = φ A σ • v := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      (StableMap.mem_centredSections.1 σ.2 ⟨0, h0⟩)
    have h2 : φ A σ = (v i₀)⁻¹ * A.map.discValue ⟨0, h0⟩ σ.1 i₀ := rfl
    rw [h2, ← hc, Pi.smul_apply, smul_eq_mul, mul_comm c, inv_mul_cancel_left₀ hi]
  have h2 (A : AssembledMap Γ m) (σ : ∀ i, lineSections A.map.curve.node A.map.toFun (lineDegree i))
      (i) : A.isAssembly.sectionCoordinates _ (σ i) =
        (fun _ => A.map.discValue ⟨0, h0⟩ σ i.rev, 0) := by
    refine Prod.ext (funext fun u => ?_) (funext fun k => (he ▸ k).elim0)
    refine Eq.trans ?_ (A.discValue_eq ⟨0, h0⟩ σ i.rev).symm
    rw [Fin.rev_rev, vertex_eq he Γ (.inl (Γ.leg ⟨0, h0⟩)) u]
    rfl
  refine (TorusBundle.hasFibres_line Γ m (.inl (Γ.leg ⟨0, h0⟩)) w).congr
    (fun A => .ofBijective (φ A) ⟨(injective_iff_map_eq_zero _).2 fun σ hσ =>
      Subtype.ext (funext fun i => ?_), fun c => ?_⟩)
    (fun A σ => ?_) (fun I σ => ?_) fun {A D k} x x₀ => ?_
  · refine (A.isAssembly.bijective_sectionCoordinates (.inl he)).1 ((h2 A σ.1 i).trans ?_)
    rw [h1, hσ, zero_smul]
    exact (map_zero _).symm
  · choose σ hσ using fun i => (A.isAssembly.bijective_sectionCoordinates
      (l := lineDegree i) (.inl he)).2 (fun _ => c * v i.rev, 0)
    have h3 (j) : A.map.discValue j σ = c • v := funext fun i => by
      rw [A.discValue_eq]
      have h4 := congrFun (congrArg Prod.fst (hσ i.rev)) (.inl (Γ.leg j))
      rw [Fin.rev_rev] at h4
      exact h4
    refine ⟨⟨σ, StableMap.mem_centredSections.2 fun j => ?_⟩, ?_⟩
    · rw [h3]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
    · refine (congrArg (fun x => (v i₀)⁻¹ * x i₀) (h3 ⟨0, h0⟩)).trans ?_
      rw [Pi.smul_apply, smul_eq_mul, mul_comm c, inv_mul_cancel_left₀ hi]
  · have h3 : α i₀.rev = w := mul_right_cancel₀ hi (hw i₀)
    refine (congrArg ((v i₀)⁻¹ * ·)
      (NaturalRepresentation.discValue_action Γ m t α A _ σ.1 i₀)).trans ?_
    rw [h3]
    exact mul_left_comm _ _ _
  · exact congrArg (fun x => (v i₀)⁻¹ * x i₀) (NaturalRepresentation.discValue_map Γ m t α I _ σ.1)
  · change (∀ i, _) ↔ Tendsto (fun r => φ (D r) (x r)) atTop (𝓝 (φ A x₀))
    have h3 (i) := tendsto_section_iff (.inl he) k (fun r => (x r).1 i) (x₀.1 i)
    refine (forall_congr' h3).trans ?_
    simp only [h2, h1]
    refine ⟨fun hx => ?_, fun hx i => .prodMk_nhds (tendsto_pi_nhds.2 fun _ =>
      hx.mul_const (v i.rev)) tendsto_const_nhds⟩
    have h4 := (tendsto_pi_nhds.1 (hx i₀.rev).fst_nhds (.inl (Γ.leg ⟨0, h0⟩))).mul_const (v i₀)⁻¹
    simp only [Fin.rev_rev, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_right₀ hi] at h4
    exact h4

/-- If the map is not constant, the sections with values in a line `ℂ v` of the normal bundle at the
discs are the vector fields along the map that vanish at the discs. -/
theorem hasFibres_centredSections_of_ne_zero (he : e ≠ 0) {t : ℂ} {α : Fin 3 → ℂ} {v : Fin 3 → ℂ}
    (hv : v 2 = 0) (hV) :
    (.sum (.pi fun u : {u : Fin a ⊕ Fin b // ∀ j, u ≠ .inl (Γ.leg j)} =>
        .line u.1 (frameWeight t (α 0) (lineDegree 0) u.1.isRight))
      (.pi fun k => .pi fun r : Finset.Ioo (0 : ℤ) (lineDegree 0 * Γ.degree k) =>
        .line (.inl (Γ.ends k).1) (α 0 - (r : ℤ) * (t / (Γ.degree k : ℕ)))) :
      TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m)).HasFibres
        (.centredSections Γ m t α (ℂ ∙ v) hV) := by
  set E := NaturalRepresentation.centredSections Γ m t α (ℂ ∙ v) hV
  have h0 (A) (σ : E.space A) (j) :
      (A.isAssembly.sectionCoordinates _ (σ.1 0)).1 (.inl (Γ.leg j)) = 0 := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (StableMap.mem_centredSections.1 σ.2 j)
    refine (A.discValue_eq j σ.1 2).symm.trans ?_
    rw [← hc, Pi.smul_apply, hv, smul_zero]
  have h1 (A : AssembledMap Γ m) (i : Fin 3) (hi : i ≠ 0)
      (σ : lineSections A.map.curve.node A.map.toFun (lineDegree i)) : σ = 0 :=
    Subtype.ext ((Submodule.eq_bot_iff _).1 (A.isAssembly.lineSections_eq_bot (by
      revert hi; fin_cases i <;> decide) ⟨0, Nat.pos_of_ne_zero he⟩) σ σ.2)
  have h2 : (0 : ℤ) < lineDegree 0 := two_pos
  refine ((TorusBundle.HasFibres.pi fun u : {u : Fin a ⊕ Fin b // ∀ j, u ≠ .inl (Γ.leg j)} =>
    TorusBundle.hasFibres_line Γ m u.1 (frameWeight t (α 0) (lineDegree 0) u.1.isRight)).sum
      (.pi fun k => .pi fun r : Finset.Ioo (0 : ℤ) (lineDegree 0 * Γ.degree k) =>
        TorusBundle.hasFibres_line Γ m (.inl (Γ.ends k).1)
          (α 0 - (r : ℤ) * (t / (Γ.degree k : ℕ))))).congr
    (fun A => .ofBijective
      (((LinearMap.funLeft ℂ ℂ Subtype.val).prodMap LinearMap.id) ∘ₗ
        A.isAssembly.sectionCoordinates (lineDegree 0) ∘ₗ LinearMap.proj 0 ∘ₗ Submodule.subtype _ :
        E.space A →ₗ[ℂ] ({u : Fin a ⊕ Fin b // ∀ j, u ≠ .inl (Γ.leg j)} → ℂ) ×
          ∀ k, Finset.Ioo (0 : ℤ) (lineDegree 0 * Γ.degree k) → ℂ)
      ⟨(injective_iff_map_eq_zero _).2 fun σ hσ => Subtype.ext (funext fun i => ?_), fun c => ?_⟩)
    (fun A σ => ?_) (fun {A A'} I σ => ?_) fun {A D k} x x₀ => ?_
  · obtain rfl | hi := eq_or_ne i 0
    · have h3 : A.isAssembly.sectionCoordinates (lineDegree 0) (σ.1 0) = 0 := by
        refine Prod.ext (funext fun u => ?_) (congrArg Prod.snd hσ :)
        by_cases hu : ∀ j, u ≠ .inl (Γ.leg j)
        · exact congrFun (congrArg Prod.fst hσ) ⟨u, hu⟩
        · obtain ⟨j, hj⟩ := not_forall.1 hu
          exact not_not.1 hj ▸ h0 A σ j
      exact (A.isAssembly.bijective_sectionCoordinates (.inr h2)).1 (h3.trans (map_zero _).symm)
    · exact h1 A i hi _
  · obtain ⟨σ, hσ⟩ := (A.isAssembly.bijective_sectionCoordinates (.inr h2)).2
      (fun u => if hu : ∀ j, u ≠ .inl (Γ.leg j) then c.1 ⟨u, hu⟩ else 0, c.2)
    have h3 (j i) : A.isAssembly.sectionValue (lineDegree i) (.inl (Γ.leg j))
        (Pi.single (M := fun i => lineSections A.map.curve.node A.map.toFun (lineDegree i)) 0 σ i) =
          0 := by
      obtain rfl | hi := eq_or_ne i 0
      · rw [Pi.single_eq_same]
        exact (congrFun (congrArg Prod.fst hσ) _).trans (dif_neg fun h => h j rfl)
      · rw [Pi.single_eq_of_ne hi, map_zero]
    refine ⟨⟨Pi.single 0 σ, StableMap.mem_centredSections.2 fun j => ?_⟩, ?_⟩
    · rw [show A.map.discValue j (Pi.single 0 σ) = 0 from
        funext fun i => (A.discValue_eq j _ i).trans (h3 j i.rev)]
      exact Submodule.zero_mem _
    · have h4 := (congrArg (A.isAssembly.sectionCoordinates (lineDegree 0)) (Pi.single_eq_same
        (M := fun i => lineSections A.map.curve.node A.map.toFun (lineDegree i)) 0 σ)).trans hσ
      exact Prod.ext (funext fun u => (congrFun (congrArg Prod.fst h4) u.1).trans (dif_pos u.2))
        (congrArg Prod.snd h4 :)
  · obtain ⟨h3, h4⟩ := A.isAssembly.sectionCoordinates_sectionAction (A.isTorusField t) (α 0)
      (σ.1 0)
    exact Prod.ext (funext fun u => h3 u.1) (funext₂ h4)
  · obtain ⟨h3, h4⟩ := A'.isAssembly.sectionCoordinates_pullSections A.isAssembly I.symm.isIso
      (fun v hv x => ⟨_, (I.symm.domain_curve v hv x).symm⟩) (ζ := fun _ => 1) (fun k z =>
        (I.symm.domain_cover k z).trans (by induction z using OnePoint.rec <;> simp)) (σ.1 0)
    exact Prod.ext (funext fun u => h3 u.1)
      (funext₂ fun k r => (h4 k r).trans (by rw [one_zpow, one_mul]; rfl))
  · have h3 := tendsto_section_iff (.inr h2) k (fun r => (x r).1 0) (x₀.1 0)
    have h5 {u : ℕ → ℂ} {c : ℂ} (hu : ∀ r, u r = 0) (hc : c = 0) : Tendsto u atTop (𝓝 c) := by
      rw [hc, funext hu]
      exact tendsto_const_nhds
    refine ⟨fun hx => ?_, fun hx i => ?_⟩
    · have h4 := h3.1 (hx 0)
      exact ⟨fun u => tendsto_pi_nhds.1 h4.fst_nhds u.1,
        fun k r => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h4.snd_nhds k) r⟩
    · obtain rfl | hi := eq_or_ne i 0
      · refine h3.2 (.prodMk_nhds (tendsto_pi_nhds.2 fun u => ?_)
          (tendsto_pi_nhds.2 fun k => tendsto_pi_nhds.2 fun r => hx.2 k r))
        by_cases hu : ∀ j, u ≠ .inl (Γ.leg j)
        · exact hx.1 ⟨u, hu⟩
        · obtain ⟨j, hj⟩ := not_forall.1 hu
          obtain rfl := not_not.1 hj
          exact h5 (fun r => h0 (D r) (x r) j) (h0 A x₀ j)
      · exact fun b y => h5
          (fun r => congrFun (congrFun (congrArg Subtype.val (h1 (D r) i hi ((x r).1 i))) b) _)
          (congrFun (congrFun (congrArg Subtype.val (h1 A i hi (x₀.1 i))) b) y)

/-- The sections with values in a line `ℂ v` of the normal bundle at the discs **form a torus
bundle**.  It has real weights if the torus has real weights on the tangent space of `X`. -/
theorem exists_hasFibres_centredSections (h0 : 0 < h) {t w : ℂ} {α : Fin 3 → ℂ} {v : Fin 3 → ℂ}
    (hv : v ≠ 0) (hv2 : v 2 = 0) (hw : ∀ i, α i.rev * v i = w * v i) (hV) :
    ∃ B : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m),
      (t.im = 0 → (∀ i, (α i).im = 0) → ∀ i, (B.weight i).im = 0) ∧
        B.HasFibres (.centredSections Γ m t α (ℂ ∙ v) hV) := by
  by_cases he : e = 0
  · refine ⟨_, fun _ hα _ => ?_, hasFibres_centredSections_of_eq_zero Γ m he h0 hv hw hV⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    exact mul_right_cancel₀ hi (hw i) ▸ hα i.rev
  · refine ⟨_, fun ht hα => ?_, hasFibres_centredSections_of_ne_zero Γ m he hv2 hV⟩
    have h1 (r : ℤ) : ((r : ℂ) * t).im = 0 := by simp [ht]
    rintro ⟨_ | _, i⟩
    · change (frameWeight t (α 0) (lineDegree 0) i.1.1.isRight).im = 0
      rw [frameWeight]
      split_ifs
      · rw [Complex.sub_im, hα, h1, sub_zero]
      · exact hα 0
    · change (α 0 - (i.2.1 : ℤ) * (t / (Γ.degree i.1 : ℕ))).im = 0
      rw [Complex.sub_im, hα, ← mul_div_assoc, Complex.div_natCast_im, h1, zero_div, sub_zero]

end GromovWitten.FixedMaps
