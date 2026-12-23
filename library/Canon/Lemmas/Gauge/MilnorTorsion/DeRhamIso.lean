/-
The de Rham isomorphism for a flat connection and an arbitrary triangulation.
-/
import Canon.Lemmas.Gauge.MilnorTorsion.StarPrimitives
import Canon.Lemmas.Gauge.ReidemeisterTorsion.StarHarmonic
import Canon.Lemmas.LinearAlgebra.RelationEquiv

/-!
# The de Rham isomorphism of a flat connection

Let a connection with local parallel frames have a system of frames on a triangulation of a
manifold.  Closed forms have primitives on the open stars, so the chase through the forms on the
open stars (`Gauge.IsReidemeisterTorsion.IsDeRhamCocycle`) compares closed forms and cocycles in
both directions: it is the graph of an isomorphism between the cohomology of the covariant
derivative complex and that of the cochain complex of the triangulation.

## Main results

* `Gauge.IsReidemeisterTorsion.exists_cochain`: every closed form has a cocycle.
* `Gauge.IsReidemeisterTorsion.exists_closed_form`: every cocycle is reached.
* `Gauge.IsReidemeisterTorsion.mem_coboundaries_iff`: exact forms and coboundaries correspond.
* `Gauge.IsReidemeisterTorsion.exists_sub_eq_frameCoboundary`: forms of the same class.
* `Gauge.IsReidemeisterTorsion.exists_deRham_equiv`: the isomorphism.
-/

namespace Gauge

open scoped Manifold ContDiff Topology

open Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace IsReidemeisterTorsion

section Cochains

variable {N r : ℕ} (F : Finset (Finset (Fin N))) (q : ℕ)

/-- The extension of the zero cochain. -/
theorem cochainExt_zero : cochainExt F q (0 : Face F q × Fin r → ℝ) = 0 := by
  funext s i
  simp [cochainExt]

/-- Sums of extended cochains. -/
theorem cochainExt_add (w w' : Face F q × Fin r → ℝ) :
    cochainExt F q (w + w') = cochainExt F q w + cochainExt F q w' := by
  funext s i
  by_cases h : s ∈ F ∧ s.card = q + 1 <;> simp [cochainExt, h]

/-- Multiples of extended cochains. -/
theorem cochainExt_smul (a : ℝ) (w : Face F q × Fin r → ℝ) :
    cochainExt F q (a • w) = a • cochainExt F q w := by
  funext s i
  by_cases h : s ∈ F ∧ s.card = q + 1 <;> simp [cochainExt, h]

end Cochains

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] {G : Submonoid 𝔸}
  {r : ℕ} {A : Connection I M G} {B : LinearMap.BilinForm ℝ 𝔸}
  {T : TriangulationB M} {e : Finset (Fin T.numVertices) → Fin r → M → 𝔸}
  {g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}
  (hA : HasLocalFrames A B r) (hFS : IsFrameSystem A B T e g)
include hA hFS

/-- Families of forms of positive degree on the open stars that the covariant derivative
annihilates have families of primitives. -/
theorem exists_star_primitives {p n : ℕ}
    {η : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin (p + 1)]→L[ℝ] 𝔸}
    (hη : IsStarFamily G T (n + 1) η)
    (hd : ∀ s, s.card = n + 1 → ∀ x ∈ openStarB T s, A.covariantExtDeriv (η s) x = 0) :
    ∃ θ : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸,
      IsStarFamily G T (n + 1) θ ∧
      ∀ s, s.card = n + 1 → ∀ x ∈ openStarB T s, A.covariantExtDeriv (θ s) x = η s x := by
  have key : ∀ s : Finset (Fin T.numVertices), ∃ θ : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸,
      s.card = n + 1 → IsLieForm G (openStarB T s) θ ∧
        ∀ x ∈ openStarB T s, A.covariantExtDeriv θ x = η s x := by
    intro s
    by_cases h : s.card = n + 1 ∧ s ∈ faces T
    · obtain ⟨θ, h1, h2⟩ :=
        hFS.isPrimitiveSet_openStar hA h.2 p (η s) (hη s h.1) (hd s h.1)
      exact ⟨θ, fun _ => ⟨h1, h2⟩⟩
    · refine ⟨0, fun hc => ?_⟩
      have hempty : ∀ x, x ∉ openStarB T s := fun x hx => h ⟨hc, mem_faces_of_card hc hx⟩
      exact ⟨fun x hx => absurd hx (hempty x), fun x hx => absurd hx (hempty x)⟩
  choose θ hθ using key
  exact ⟨θ, fun s hs => (hθ s hs).1, fun s hs => (hθ s hs).2⟩

/-- A family of forms that the covariant derivative annihilates, with vanishing alternating sums,
corresponds to a cochain. -/
theorem exists_isDeRhamCocycle_covariant {p q : ℕ}
    {η : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸}
    (hη : IsStarFamily G T (q + 1) η)
    (hd : ∀ s, s.card = q + 1 → ∀ x ∈ openStarB T s, A.covariantExtDeriv (η s) x = 0)
    (h0 : ∀ s, s.card = q + 2 → ∀ x ∈ openStarB T s, cechSum η s x = 0) :
    ∃ c, IsDeRhamCocycle A T e p q η c :=
  exists_isDeRhamCocycle_of_nested hFS (W := fun _ s => openStarB T s) (K := p)
    ⟨fun _ s => isOpen_openStar T s, fun _ _ => Subset.rfl, fun _ _ _ h => openStar_anti T h,
      fun _ _ => Subset.rfl, fun p _ _ s hs η => hFS.isPrimitiveSet_openStar hA hs p η⟩ 0
    (by omega) (fun s _ hs => hη s hs) (fun s _ hs => hd s hs) fun s _ hs => h0 s hs

/-- If the forms are the alternating sums of forms that the covariant derivative annihilates, the
cochain is a coboundary. -/
theorem exists_eq_frameCoboundary_covariant {p m : ℕ}
    {η β : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸}
    {c : Finset (Fin T.numVertices) → Fin r → ℝ} (hβ : IsStarFamily G T (m + 1) β)
    (hd : ∀ s, s.card = m + 1 → ∀ x ∈ openStarB T s, A.covariantExtDeriv (β s) x = 0)
    (heq : ∀ s, s.card = m + 2 → ∀ x ∈ openStarB T s, η s x = cechSum β s x)
    (hc : IsDeRhamCocycle A T e p (m + 1) η c) :
    ∃ b, ∀ t ∈ faces T, t.card = p + m + 2 → c t = frameCoboundary g b t := by
  induction p generalizing m with
  | zero =>
    obtain ⟨b, hb⟩ := hFS.exists_eq_frameForm_covariant (fun s _ => hβ s) (fun s _ => hd s)
    refine ⟨b, fun t ht htc => ?_⟩
    obtain ⟨x, hx⟩ := openStar_nonempty T ht
    have htc' : t.card = m + 2 := by omega
    refine sub_eq_zero.1 (hFS.eq_zero_of_sum_eq_zero ht hx ?_)
    have h1 : cechSum (frameForm (I := I) e b) t x = cechSum β t x := by
      rw [cechSum_apply, cechSum_apply]
      refine cechSum_congr fun v hv => ?_
      have hcard : (t.erase v).card = m + 1 := by
        rw [Finset.card_erase_of_mem hv]; omega
      have hxv := openStar_anti T (Finset.erase_subset v t) hx
      ext w
      rw [Subsingleton.elim w 0]
      exact (hb _ (mem_faces_of_card hcard hxv) hcard x hxv).symm
    rw [hFS.cechSum_frameForm b ht (by omega) hx, ← heq t htc' x hx] at h1
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
    rw [← hc t ht htc' x hx]
    exact (congrArg (fun F : TangentSpace I x [⋀^Fin 0]→L[ℝ] 𝔸 => F 0) h1).symm
  | succ p ih =>
    obtain ⟨γ, hγ, hγd⟩ := exists_star_primitives hA hFS hβ hd
    obtain ⟨θ, hθ, hθd, hrel⟩ := exists_star_primitive_covariant hc
    obtain ⟨b, hb⟩ := ih (m := m + 1) (β := fun s => θ s - cechSum γ s)
      (fun s hs => (hθ s hs).sub (hγ.cechSum s hs)) (fun s hs x hx => by
        rw [covariantExtDeriv_sub_apply (hθ s hs) (hγ.cechSum s hs) hx, hθd s hs x hx,
          hγ.covariantExtDeriv_cechSum hs hx, heq s hs x hx, cechSum_apply, sub_eq_zero]
        exact (cechSum_congr fun v hv => hγd _ (by rw [Finset.card_erase_of_mem hv, hs]; rfl) x
          (openStar_anti T (Finset.erase_subset v s) hx)).symm)
      (fun s _ x _ => by rw [cechSum_sub, cechSum_cechSum, sub_zero]) hrel
    exact ⟨b, fun t ht htc => hb t ht (by omega)⟩

/-- Every cocycle is the cochain of a family of forms that the covariant derivative annihilates,
with vanishing alternating sums. -/
theorem exists_family_of_cocycle_covariant {p q : ℕ} {c : Finset (Fin T.numVertices) → Fin r → ℝ}
    (hc : ∀ t ∈ faces T, t.card = p + q + 2 → frameCoboundary g c t = 0) :
    ∃ η : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸,
      IsStarFamily G T (q + 1) η ∧
      (∀ s, s.card = q + 1 → ∀ x ∈ openStarB T s, A.covariantExtDeriv (η s) x = 0) ∧
      (∀ s, s.card = q + 2 → ∀ x ∈ openStarB T s, cechSum η s x = 0) ∧
      IsDeRhamCocycle A T e p q η c := by
  have := T.toHomeomorph.t2Space
  induction p generalizing q with
  | zero =>
    refine ⟨frameForm e c,
      fun s hs x hx => (hFS.isLieForm_frameForm_covariant hA c (mem_faces_of_card hs hx)).1 x hx,
      fun s hs x hx => (hFS.isLieForm_frameForm_covariant hA c (mem_faces_of_card hs hx)).2 x hx,
      fun s hs x hx => ?_, fun s _ _ x _ => rfl⟩
    have hsf := mem_faces_of_card (n := q + 1) hs hx
    rw [hFS.cechSum_frameForm c hsf (by omega) hx]
    ext w
    simp [frameForm, hc s hsf (by omega)]
  | succ p ih =>
    obtain ⟨η', hη', hη'd, hη'0, hrel⟩ := ih (q := q + 1) fun t ht htc => hc t ht (by omega)
    obtain ⟨θ, hθ, hθeq⟩ := hη'.exists_cechSum_eq hη'0
    refine ⟨fun s => A.covariantExtDeriv (θ s),
      fun s hs => hA.isLieForm_covariantExtDeriv (isOpen_openStar T s) (hθ s hs),
      fun s hs x hx => hA.covariantExtDeriv_covariantExtDeriv (isOpen_openStar T s) (hθ s hs) hx,
      fun s hs x hx => ?_, θ, fun s _ hs x hx => ⟨(hθ s hs x hx).1, (hθ s hs x hx).2, rfl⟩,
      hrel.congr (fun s hs x hx => (hθeq s hs x hx).symm) fun _ _ _ => rfl⟩
    rw [cechSum_apply, ← hθ.covariantExtDeriv_cechSum hs hx,
      covariantExtDeriv_congr_of_eqOn (isOpen_openStar T s) (hθeq s hs) hx, hη'd s hs x hx]

variable {q : ℕ} {η : LinearMap.ker (A.covariantExtDerivLinear q)}
  {w : Face (faces T) q × Fin r → ℝ}

/-- Every closed form corresponds to a cochain. -/
theorem exists_cochain (η : LinearMap.ker (A.covariantExtDerivLinear q)) :
    ∃ w, IsDeRhamCocycle A T e q 0 (fun _ => η.1.1) (cochainExt (faces T) q w) := by
  obtain ⟨c, hc⟩ := exists_isDeRhamCocycle_covariant hA hFS (q := 0) (η := fun _ => η.1.1)
    (fun _ _ => isLieForm_of_mem η.1.2 _) (fun _ _ x _ => congrFun (LinearMap.mem_ker.1 η.2) x)
    fun s hs x _ => cechSum_const_apply _ hs x
  refine ⟨fun a => c a.1.1 a.2, hc.congr (fun _ _ _ _ => rfl) fun s hs hcard => funext fun i => ?_⟩
  exact (cochainExt_of_mem (fun a : Face (faces T) q × Fin r => c a.1.1 a.2) ⟨hs, hcard⟩ i).symm

omit hA [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ 𝔸] in
/-- The cochain of a closed form is a cocycle. -/
theorem coboundary_mulVec_of_closed
    (h : IsDeRhamCocycle A T e q 0 (fun _ => η.1.1) (cochainExt (faces T) q w)) :
    (coboundary (faces T) g (q + 1) q).mulVec w = 0 := by
  funext ⟨⟨a, ha⟩, i⟩
  rw [coboundary_mulVec_cochainExt, frameCoboundary_eq_zero_of_cocycle hFS
    (fun s hs x _ => cechSum_const_apply _ hs x) h a ha.1 ha.2]
  rfl

omit hA hFS [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ 𝔸] [IsManifold I ∞ M] in
/-- The coboundary of a cochain, extended to all sets of vertices. -/
theorem cochainExt_coboundary_mulVec (b : Face (faces T) q × Fin r → ℝ)
    {t : Finset (Fin T.numVertices)} (ht : t ∈ faces T) (htc : t.card = q + 2) :
    cochainExt (faces T) (q + 1) ((coboundary (faces T) g (q + 1) q).mulVec b) t =
      frameCoboundary g (cochainExt (faces T) q b) t := by
  funext i
  rw [cochainExt_of_mem _ ⟨ht, htc⟩, coboundary_mulVec_cochainExt]

/-- A closed form is exact exactly when its cochains are coboundaries. -/
theorem mem_coboundaries_iff
    (h : IsDeRhamCocycle A T e q 0 (fun _ => η.1.1) (cochainExt (faces T) q w)) :
    η.1.1 ∈ A.coboundaries q ↔ ∃ b, (coboundary (faces T) g q (q - 1)).mulVec b = w := by
  have := T.toHomeomorph.t2Space
  cases q with
  | zero =>
    rw [coboundary_eq_zero_of_ne (faces T) g (p := 0) (q := 0 - 1) (by omega)]
    simp only [Matrix.zero_mulVec, exists_const]
    constructor
    · intro hη
      funext ⟨⟨s, hs, hcard⟩, i⟩
      obtain ⟨x, hx⟩ := openStar_nonempty T hs
      have h1 := h s hs hcard x hx
      dsimp only at h1
      rw [(Submodule.mem_bot ℝ).1 hη] at h1
      have h2 := hFS.eq_zero_of_sum_eq_zero hs hx h1.symm
      exact ((cochainExt_of_mem w ⟨hs, hcard⟩ i).symm.trans (congrFun h2 i)).symm
    · rintro rfl
      refine (Submodule.mem_bot ℝ).2 (funext fun x => ?_)
      obtain ⟨v, hv⟩ := exists_mem_openStar_singleton T x
      have h1 := h {v} (mem_faces.2 (T.complex.singleton_mem v)) (Finset.card_singleton v) x hv
      ext u
      rw [Subsingleton.elim u 0, h1]
      simp [cochainExt]
  | succ p =>
    constructor
    · rintro ⟨φ, hφ⟩
      obtain ⟨θ, hθ, hθd, hrel⟩ := exists_star_primitive_covariant h
      have hφd : ∀ x, A.covariantExtDeriv φ.1 x = η.1.1 x := fun x => congrFun hφ x
      obtain ⟨b, hb⟩ := exists_eq_frameCoboundary_covariant hA hFS (m := 0)
        (β := fun s => θ s - φ.1) (fun s hs => (hθ s hs).sub (isLieForm_of_mem φ.2 _))
        (fun s hs x hx => by
          rw [covariantExtDeriv_sub_apply (hθ s hs) (isLieForm_of_mem φ.2 _) hx, hθd s hs x hx,
            hφd, sub_self])
        (fun s hs x _ => by
          rw [cechSum_sub, Pi.sub_apply, cechSum_const_apply φ.1 hs x, sub_zero]) hrel
      refine ⟨fun a => b a.1.1 a.2, funext fun ⟨⟨s, hs⟩, i⟩ => ?_⟩
      rw [coboundary_mulVec_cochainExt, ← cochainExt_of_mem w hs i, hb s hs.1 hs.2]
      refine Finset.sum_congr rfl fun v hv => congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
      have hcard : (s.erase v).card = p + 1 - 1 + 1 := by
        rw [Finset.card_erase_of_mem hv, hs.2]
        omega
      rw [cochainExt_of_mem _ ⟨mem_faces.2 (T.down_closed s (mem_faces.1 hs.1) _
        (Finset.erase_subset v s) (Finset.card_pos.1 (by omega))), hcard⟩]
    · rintro ⟨b, rfl⟩
      obtain ⟨ξ, hξ, hξd⟩ := exists_covariantExtDeriv_eq_of_frameCoboundary hA hFS h
        fun t ht htc => cochainExt_coboundary_mulVec b ht htc
      exact ⟨⟨ξ, hξ⟩, hξd⟩

/-- Cochains of closed forms of the same class differ by a coboundary. -/
theorem exists_sub_eq_frameCoboundary {η' : LinearMap.ker (A.covariantExtDerivLinear q)}
    {c c' : Finset (Fin T.numVertices) → Fin r → ℝ}
    (hη : (Submodule.Quotient.mk η : A.twistedCohomology q) = Submodule.Quotient.mk η')
    (hc : IsDeRhamCocycle A T e q 0 (fun _ => η.1.1) c)
    (hc' : IsDeRhamCocycle A T e q 0 (fun _ => η'.1.1) c') :
    ∃ b, ∀ t ∈ faces T, t.card = q + 1 → c t - c' t = frameCoboundary g b t := by
  let w : Face (faces T) q × Fin r → ℝ := fun a => c a.1.1 a.2 - c' a.1.1 a.2
  have hw : ∀ t ∈ faces T, t.card = q + 1 → c t - c' t = cochainExt (faces T) q w t :=
    fun t ht htc => funext fun i => (cochainExt_of_mem w ⟨ht, htc⟩ i).symm
  have h : IsDeRhamCocycle A T e q 0 (fun _ => (η - η').1.1) (cochainExt (faces T) q w) :=
    (hc.add (hc'.smul (-1))).congr (fun _ _ x _ => by simp [sub_eq_add_neg])
      fun t ht htc => by rw [← hw t ht (by omega)]; simp [sub_eq_add_neg]
  obtain ⟨b, hb⟩ := (mem_coboundaries_iff hA hFS h).1
    (Submodule.mem_comap.1 ((Submodule.Quotient.eq _).1 hη))
  cases q with
  | zero =>
    refine ⟨0, fun t ht htc => (hw t ht htc).trans ?_⟩
    rw [← hb, coboundary_eq_zero_of_ne (faces T) g (p := 0) (q := 0 - 1) (by omega),
      Matrix.zero_mulVec, cochainExt_zero]
    funext i
    simp [frameCoboundary]
  | succ p =>
    exact ⟨cochainExt (faces T) p b, fun t ht htc => by
      rw [hw t ht htc, ← hb]
      exact cochainExt_coboundary_mulVec b ht htc⟩

/-- Every cocycle is the cochain of a closed form. -/
theorem exists_closed_form (hw : (coboundary (faces T) g (q + 1) q).mulVec w = 0) :
    ∃ η : LinearMap.ker (A.covariantExtDerivLinear q),
      IsDeRhamCocycle A T e q 0 (fun _ => η.1.1) (cochainExt (faces T) q w) := by
  have := T.toHomeomorph.t2Space
  obtain ⟨ζ, hζ, hζd, hζ0, hrel⟩ := exists_family_of_cocycle_covariant hA hFS (p := q) (q := 0)
    (c := cochainExt (faces T) q w) fun t ht htc => by
      rw [← cochainExt_coboundary_mulVec w ht htc, hw]
      funext i
      simp [cochainExt]
  obtain ⟨κ, hκ, hκeq⟩ := hζ.exists_cechSum_eq hζ0
  have hκmem : κ ∅ ∈ lieAlgebraForms I M G q := IsLieForm.mem (openStarB_empty T ▸ hκ ∅ rfl)
  have heq : ∀ s : Finset (Fin T.numVertices), s.card = 0 + 1 → ∀ x ∈ openStarB T s,
      ζ s x = κ ∅ x := by
    intro s hs x hx
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hs
    exact (hκeq {v} hs x hx).symm.trans (cechSum_singleton_apply κ v x)
  refine ⟨⟨⟨κ ∅, hκmem⟩, LinearMap.mem_ker.2 (funext fun x => ?_)⟩, hrel.congr heq fun _ _ _ => rfl⟩
  obtain ⟨v, hv⟩ := exists_mem_openStar_singleton T x
  exact (covariantExtDeriv_congr_of_eqOn (isOpen_openStar T {v})
    (fun y hy => heq {v} (Finset.card_singleton v) y hy) hv).symm.trans
      (hζd {v} (Finset.card_singleton v) x hv)

omit [FiniteDimensional ℝ E] in
/-- Every coboundary is a cochain of the zero form of positive degree. -/
theorem isDeRhamCocycle_zero_frameCoboundary (p n : ℕ)
    (b : Finset (Fin T.numVertices) → Fin r → ℝ) :
    IsDeRhamCocycle A T e (p + 1) n 0 (frameCoboundary g b) := by
  induction p generalizing n with
  | zero =>
    refine ⟨frameForm e b, fun s hs _ x hx => ?_, fun s hs hcard x hx => ?_⟩
    · obtain ⟨h1, h2⟩ := hFS.isLieForm_frameForm_covariant hA b hs
      exact ⟨(h1 x hx).1, (h1 x hx).2, h2 x hx⟩
    · exact congrArg (fun F : TangentSpace I x [⋀^Fin 0]→L[ℝ] 𝔸 => F 0)
        (hFS.cechSum_frameForm (I := I) b hs (by omega) hx)
  | succ p ih =>
    refine ⟨0, fun s _ _ x hx => ⟨(isLieForm_zero (G := G) x hx).1,
      (isLieForm_zero (G := G) x hx).2, ?_⟩, ?_⟩
    · simpa using A.covariantExtDeriv_smul_apply 0
        (0 : (x : M) → TangentSpace I x [⋀^Fin (p + 1)]→L[ℝ] 𝔸) x
    · convert ih (n + 1) using 1
      funext s
      simp

/-- **The de Rham isomorphism.**  For a connection with local frames and a system of frames on
any triangulation, the correspondence between closed forms and cocycles is the graph of an
isomorphism from the cohomology of the covariant derivative complex to the cohomology of the
cochain complex of the triangulation. -/
theorem exists_deRham_equiv (q : ℕ) :
    ∃ Φ : A.twistedCohomology q ≃ₗ[ℝ]
        LinearMap.ker (coboundary (faces T) g (q + 1) q).mulVecLin ⧸
          (LinearMap.range (coboundary (faces T) g q (q - 1)).mulVecLin).comap
            (LinearMap.ker (coboundary (faces T) g (q + 1) q).mulVecLin).subtype,
      ∀ (η : LinearMap.ker (A.covariantExtDerivLinear q))
        (z : LinearMap.ker (coboundary (faces T) g (q + 1) q).mulVecLin),
        Φ (Submodule.Quotient.mk η) = Submodule.Quotient.mk z ↔
          IsDeRhamCocycle A T e q 0 (fun _ => η.1.1) (cochainExt (faces T) q z.1) := by
  let R : Submodule ℝ (LinearMap.ker (A.covariantExtDerivLinear q) ×
      LinearMap.ker (coboundary (faces T) g (q + 1) q).mulVecLin) :=
    { carrier := {p | IsDeRhamCocycle A T e q 0 (fun _ => p.1.1.1) (cochainExt (faces T) q p.2.1)}
      add_mem' := fun {p p'} h h' => by
        have h1 := IsDeRhamCocycle.add h h'
        rwa [← cochainExt_add] at h1
      zero_mem' := by
        have h1 := isDeRhamCocycle_zero_zero A T e q 0
        rwa [← cochainExt_zero (faces T) q] at h1
      smul_mem' := fun a p h => by
        have h1 := IsDeRhamCocycle.smul a h
        rwa [← cochainExt_smul] at h1 }
  have hR : ∀ η z, (η, z) ∈ R ↔
    IsDeRhamCocycle A T e q 0 (fun _ => η.1.1) (cochainExt (faces T) q z.1) := fun _ _ => Iff.rfl
  have hzero : ∀ z : LinearMap.ker (coboundary (faces T) g (q + 1) q).mulVecLin,
      (∃ b, (coboundary (faces T) g q (q - 1)).mulVec b = z.1) → (0, z) ∈ R := by
    rintro z ⟨b, hb⟩
    rw [hR, ← hb]
    cases q with
    | zero =>
      rw [coboundary_eq_zero_of_ne (faces T) g (p := 0) (q := 0 - 1) (by omega),
        Matrix.zero_mulVec, cochainExt_zero]
      exact isDeRhamCocycle_zero_zero A T e 0 0
    | succ p =>
      exact (isDeRhamCocycle_zero_frameCoboundary hA hFS p 0 (cochainExt (faces T) p b)).congr
        (fun _ _ _ _ => rfl) fun t ht htc => (cochainExt_coboundary_mulVec b ht htc).symm
  refine Submodule.exists_quotient_equiv_of_relation (L := R) (fun η => ?_) (fun z => ?_)
    (fun η => ⟨fun h => ?_, fun h => ?_⟩) fun z => ⟨fun h => ?_, hzero z⟩
  · obtain ⟨w, hw⟩ := exists_cochain hA hFS η
    exact ⟨⟨w, coboundary_mulVec_of_closed hFS hw⟩, hw⟩
  · exact exists_closed_form hA hFS z.2
  · exact (mem_coboundaries_iff hA hFS h).2 ⟨0, by simp⟩
  · obtain ⟨w, hw⟩ := exists_cochain hA hFS η
    have hz := hzero ⟨w, coboundary_mulVec_of_closed hFS hw⟩ ((mem_coboundaries_iff hA hFS hw).1 h)
    simpa using R.sub_mem (x := (η, ⟨w, coboundary_mulVec_of_closed hFS hw⟩)) hw hz
  · exact (mem_coboundaries_iff hA hFS h).1 (Submodule.zero_mem _)

end IsReidemeisterTorsion

end

end Gauge
