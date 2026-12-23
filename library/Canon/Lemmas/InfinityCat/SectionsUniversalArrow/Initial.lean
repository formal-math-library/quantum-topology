import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.InitialOverEdge
import Canon.Lemmas.InfinityCat.InitialSectionAnodyne
import Canon.Lemmas.InfinityCat.RelativeAdjoint.InitialFromFibres
import Canon.Lemmas.InfinityCat.RelativeColimitEdge

/-!
# Pointwise universal arrows out of a section

Let `U : M ⟶ N` be a map of coCartesian fibrations over `S` that preserves coCartesian edges and
`y : K ⟶ N` a map sending every edge to a coCartesian edge.  A vertical arrow out of a value of `y`
into a value of `U` is an arrow of a fibre.  If every value of `y` has such an arrow that is
universal to the map of fibres, and these stay universal along coCartesian edges over the edges of
`K`, then they are initial among the vertical arrows over `K`, so they extend over `K`, and their
targets form a map `K ⟶ M` sending every edge to a coCartesian edge (Lurie, *Higher algebra*,
Proposition 7.3.2.6).  Universality is asked only along the edges of `K`, which is all that base
change along the maps of a cover gives.

## Main definitions and results

* `InfinityCat.vertArrows.fibreArrow`: the arrow of a fibre of a vertical arrow out of `y`.
* `InfinityCat.vertArrows.isInitialOver_of_isUniversalArrow`: universal arrows are initial.
* `InfinityCat.vertArrows.exists_section_isUniversalArrow`: the section.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {Z K M S : SSet.{u}}

/-- A section with initial values sends an edge to an edge with coCartesian image as soon as the
edge has some lift with coCartesian image, out of the value and into an initial vertex. -/
theorem IsInitialOver.isCoCartesianEdge_app_of_lift [Quasicategory Z] [Quasicategory S]
    {π : Z ⟶ K} {r : Z ⟶ M} {p : M ⟶ S} (hp : InnerFibration p) {s : K ⟶ Z} (hs : s ≫ π = 𝟙 K)
    (hinit : ∀ k, IsInitialOver π (s.app _ k)) (e : K _⦋1⦌) (d : Z _⦋1⦌)
    (hd : Z.δ 1 d = s.app _ (K.δ 1 e)) (hdπ : π.app _ d = e)
    (hdr : IsCoCartesianEdge p (r.app _ d)) (hw : IsInitialOver π (Z.δ 0 d)) :
    IsCoCartesianEdge p (r.app _ (s.app _ e)) := by
  have hsπ : ∀ {n} (x : K.obj n), π.app n (s.app n x) = x := fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hs _) x
  obtain ⟨T, hT₂, hT₁, hTπ⟩ := IsInitialOver.exists_triangle (π := π) d (s.app _ e)
    ((SSet.δ_naturality_apply s 1 e).symm.trans hd.symm) (K.σ 1 e)
    ((δ_comp_σ_succ_apply (i := (1 : Fin 2)) e).trans hdπ.symm)
    ((δ_comp_σ_self_apply (i := (1 : Fin 2)) e).trans (hsπ e).symm)
    (hd.symm ▸ hinit _) hw (SSet.δ_naturality_apply s 0 e ▸ hinit _)
  let v : Edge (Z.δ 0 d) (Z.δ 0 (s.app _ e)) := Edge.mk (Z.δ 0 T)
    (by
      rw [← hT₂]
      exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide) T).symm)
    (by
      rw [← hT₁]
      exact δ_comp_δ_self_apply (i := (0 : Fin 2)) T)
  have hπy : π.app _ (Z.δ 0 d) = K.δ 0 e := by rw [SSet.δ_naturality_apply, hdπ]
  have hv : π.app _ v.edge = K.σ 0 (K.δ 0 e) := by
    change π.app _ (Z.δ 0 T) = _
    rw [SSet.δ_naturality_apply, hTπ]
    exact δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide) e
  have hvI : Z.IsInvertibleEdge v.edge :=
    hw.isInvertibleEdge (SSet.δ_naturality_apply s 0 e ▸ hinit _) v
      ((Edge.InvStruct.invStructId (π.app _ (Z.δ 0 d))).ofEq
        ((congrArg (K.σ 0) hπy).trans hv.symm))
  have hvcc : IsCoCartesianEdge p (r.app _ v.edge) :=
    isCoCartesianEdge_of_isInvertibleEdge hp (v.map r) (hvI.elim fun I => ⟨(I.map r).ofEq rfl⟩)
  have h := IsCoCartesianEdge.long_of_triangle hp (r.app _ T)
    (by rw [← SSet.δ_naturality_apply, hT₂]; exact hdr)
    (by rw [← SSet.δ_naturality_apply]; exact hvcc)
  rwa [← SSet.δ_naturality_apply, hT₁] at h

namespace vertArrows

variable {N : SSet.{u}} {p : M ⟶ S} {q : N ⟶ S} {U : M ⟶ N} {u : K ⟶ S} {y : K ⟶ N}

/-- The value of a map over `u` lies in the fibre over the value of `u`. -/
theorem app_mem_fibre (hu : y ≫ q = u) (k : K _⦋0⦌) :
    y.app _ k ∈ (fibre q (u.app _ k)).obj (op ⦋0⦌) :=
  (vertex_mem_fibre_iff _ _ _).2 (ConcreteCategory.congr_hom (NatTrans.congr_app hu _) k :)

/-- The target of a vertical arrow out of a value of `y` lies in the fibre of the source. -/
theorem target_mem_fibre (hp' : U ≫ q = p) (hu : y ≫ q = u) (z : (vertArrows q y U) _⦋0⦌) :
    (π₁ q y U).app _ z ∈ (fibre p (u.app _ ((π₀ q y U).app _ z))).obj (op ⦋0⦌) := by
  subst hp' hu
  exact (vertex_mem_fibre_iff _ _ _).2
    (ConcreteCategory.congr_hom (NatTrans.congr_app π₁_comp_eq _) z :)

/-- The target of a vertical arrow, as a vertex of the fibre of its source. -/
noncomputable def fibreTarget (hp' : U ≫ q = p) (hu : y ≫ q = u)
    (z : (vertArrows q y U) _⦋0⦌) :
    (fibre p (u.app _ ((π₀ q y U).app _ z)) : SSet.{u}) _⦋0⦌ :=
  ⟨(π₁ q y U).app _ z, target_mem_fibre hp' hu z⟩

/-- The edge of a vertical arrow lies in the fibre of its source. -/
theorem cylinderEdge_mem_fibre (hu : y ≫ q = u) (z : (vertArrows q y U) _⦋0⦌) :
    cylinderEdge (arrow (SSet.const (X := Δ[0]) z)) (stdSimplex.obj₀Equiv.symm 0) ∈
      (fibre q (u.app _ ((π₀ q y U).app _ z))).obj (op ⦋1⦌) := by
  subst hu
  refine mem_fibre_of_app_eq (SimplexCategory.σ 0) ?_
  rw [← cylinderEdge_comp, arrow_comp_proj, cylinderEdge_snd]
  refine congrArg _ ?_
  simp

/-- The arrow of a fibre of a vertical arrow out of a value of `y`. -/
noncomputable def fibreArrow (hp' : U ≫ q = p) (hu : y ≫ q = u)
    (z : (vertArrows q y U) _⦋0⦌) :
    Edge (X := (fibre q (u.app _ ((π₀ q y U).app _ z)) : SSet.{u}))
      ⟨y.app _ ((π₀ q y U).app _ z), app_mem_fibre hu _⟩
      ((fibreMap U hp' _).app _ (fibreTarget hp' hu z)) :=
  Edge.mk ⟨_, cylinderEdge_mem_fibre hu z⟩
    (Subtype.ext ((δ_one_cylinderEdge _ _).trans (by rw [endIncl_zero_arrow]; simp)))
    (Subtype.ext ((δ_zero_cylinderEdge _ _).trans
      (by rw [endIncl_one_arrow]; simp [fibreTarget, fibreMap]; rfl)))

/-- An arrow of a fibre out of a value of `y` is the arrow of a vertical arrow. -/
theorem exists_fibreArrow_universal (hp' : U ≫ q = p) (hu : y ≫ q = u) (k : K _⦋0⦌)
    {x : (fibre p (u.app _ k) : SSet.{u}) _⦋0⦌}
    (a : Edge (X := (fibre q (u.app _ k) : SSet.{u})) ⟨y.app _ k, app_mem_fibre hu k⟩
      ((fibreMap U hp' _).app _ x))
    (ha : IsUniversalArrow (fibreMap U hp' _) a) :
    ∃ z, (π₀ q y U).app _ z = k ∧
      IsUniversalArrow (fibreMap U hp' _) (fibreArrow hp' hu z) := by
  obtain ⟨x, hx⟩ := x
  let H : Δ[1] ⊗ (Δ[0] : SSet.{u}) ⟶ N := fst _ _ ≫ SSet.yonedaEquiv.symm a.edge.1
  have hend : ∀ ε : Fin 2, endIncl ε (Δ[0] : SSet.{u}) ≫ H =
      SSet.const (N.δ ε.rev a.edge.1) := fun ε => by
    rw [lift_fst_assoc, SSet.const_comp]
    congr 1
    fin_cases ε
    · exact (δ_one_yonedaEquiv (SSet.yonedaEquiv.symm a.edge.1)).symm.trans
        (by rw [Equiv.apply_symm_apply]; rfl)
    · exact (δ_zero_yonedaEquiv (SSet.yonedaEquiv.symm a.edge.1)).symm.trans
        (by rw [Equiv.apply_symm_apply]; rfl)
  obtain ⟨m, hm₀, hm₁, hma⟩ := exists_lift (q := q) (f₀ := y) (f₁ := U)
    (SSet.const k : Δ[0] ⟶ K) (SSet.const x) H
    (by rw [hend, const_comp]; exact congrArg SSet.const (congrArg Subtype.val a.src_eq))
    (by rw [hend, const_comp]; exact congrArg SSet.const (congrArg Subtype.val a.tgt_eq))
    (by
      have hq : SSet.yonedaEquiv.symm a.edge.1 ≫ q = SSet.const (q.app _ (y.app _ k)) := by
        rw [(vertex_mem_fibre_iff _ _ _).1 (app_mem_fibre hu k)]
        refine SSet.yonedaEquiv.injective ?_
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact (ConcreteCategory.congr_hom
          (NatTrans.congr_app (fibre_ι_comp q (u.app _ k)) _) a.edge :)
      rw [Category.assoc, hq, comp_const, const_comp, comp_const]
      rfl)
  have hm : m = SSet.const (SSet.yonedaEquiv m) := by
    rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hk : (π₀ q y U).app _ (SSet.yonedaEquiv m) = k := by
    rw [← SSet.yonedaEquiv_comp, hm₀, SSet.yonedaEquiv_const]
  have hx' : (π₁ q y U).app _ (SSet.yonedaEquiv m) = x := by
    rw [← SSet.yonedaEquiv_comp, hm₁, SSet.yonedaEquiv_const]
  have he : cylinderEdge (arrow (SSet.const (X := Δ[0]) (SSet.yonedaEquiv m)))
      (stdSimplex.obj₀Equiv.symm 0) = a.edge.1 := by
    rw [← hm, hma, cylinderEdge, ← Category.assoc, lift_fst, Category.id_comp,
      Equiv.apply_symm_apply]
  generalize SSet.yonedaEquiv m = z at hk hx' he
  subst hk hx'
  exact ⟨z, rfl, (Edge.ext (Subtype.ext he.symm) : a = fibreArrow hp' hu z) ▸ ha⟩

section

variable (hp' : U ≫ q = p) (hq : IsCoCartesianFibration q) (hp : IsCoCartesianFibration p)
  (hU : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q (U.app _ e))
  (hu : y ≫ q = u) (hy : ∀ e : K _⦋1⦌, IsCoCartesianEdge q (y.app _ e))

/-- A universal arrow is initial among the vertical arrows of its fibre out of values of `y`. -/
theorem isFibrewiseInitialOver_id_of_isUniversalArrow [InnerFibration q] [InnerFibration p]
    (z : (vertArrows q y U) _⦋0⦌)
    (hz : IsUniversalArrow (fibreMap U hp' _) (fibreArrow hp' hu z)) :
    IsFibrewiseInitialOver (π₀ q y U) (𝟙 K) z := by
  subst hp' hu
  obtain ⟨φ, hφ₀, hφ₁, hφa⟩ := exists_lift (q := q) (f₀ := 𝟙 N) (f₁ := U) (π₀ q y U ≫ y)
    (π₁ q y U) (arrow (𝟙 (vertArrows q y U)))
    (by rw [endIncl_zero_arrow, Category.id_comp, Category.comp_id])
    (by rw [endIncl_one_arrow, Category.id_comp])
    (by rw [arrow_comp_proj]; simp)
  intro n σ τ hστ hσz hτ
  rw [Category.comp_id, NatTrans.id_app] at hτ
  replace hτ : τ = SSet.const ((π₀ q y U).app _ z) := hτ
  have hφz : cylinderEdge (arrow (SSet.const (X := Δ[0]) (φ.app _ z)))
      (stdSimplex.obj₀Equiv.symm 0) =
        cylinderEdge (arrow (SSet.const (X := Δ[0]) z)) (stdSimplex.obj₀Equiv.symm 0) := by
    rw [← const_comp z φ, arrow_comp, hφa, ← arrow_comp, Category.comp_id]
  have hz₀ : (π₀ q (𝟙 N) U).app _ (φ.app _ z) = y.app _ ((π₀ q y U).app _ z) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hφ₀ _) z :)
  obtain ⟨l, hl, hlτ⟩ := isFibrewiseInitialOver_of_isUniversalArrow (φ.app _ z)
    (fibreArrow rfl rfl z) (ConcreteCategory.congr_hom (NatTrans.congr_app hφ₁ _) z :) hz₀ hφz hz
    n (σ ≫ φ) (τ ≫ y) (by rw [Category.assoc, hφ₀, reassoc_of% hστ])
    (congrArg (φ.app _) hσz)
    (by rw [hz₀, hτ, Category.assoc, const_comp]; rfl)
  obtain ⟨m, hm₀, hm₁, hma⟩ := exists_lift (q := q) (f₀ := y) (f₁ := U) τ
    (l ≫ π₁ q (𝟙 N) U) (arrow l)
    (by rw [endIncl_zero_arrow, Category.comp_id, hlτ])
    (by rw [endIncl_one_arrow, Category.assoc])
    (by rw [arrow_comp_proj, Category.id_comp, reassoc_of% hlτ])
  refine ⟨m, hom_ext ?_ ?_ ?_, hm₀⟩
  · rw [Category.assoc, hm₀, hστ]
  · rw [Category.assoc, hm₁, reassoc_of% hl, hφ₁]
  · rw [arrow_comp, hma, ← arrow_comp, hl, arrow_comp, hφa, ← arrow_comp, Category.comp_id]

include hq hp hU hy hp' in
/-- Vertical arrows out of values of `y` are transported along every cylinder of `K`, moving
their targets along coCartesian edges. -/
theorem hasForwardTransport_source :
    HasForwardTransport (π₀ q y U ≫ 𝟙 K)
      (fun e => IsCoCartesianEdge p ((π₁ q y U).app _ e)) := by
  subst hp'
  intro A L i _ a H g hH hg hg₀ hk
  rw [Category.comp_id] at hg hH
  obtain ⟨x₁, hx₁q, hx₁i, hx₁a, hx₁k⟩ := hp.hasForwardTransport i (a ≫ π₁ q y U) (H ≫ y ≫ q)
    (g ≫ π₁ q y U) (by rw [reassoc_of% hH, Category.assoc, π₁_comp_proj])
    (by rw [Category.assoc, π₁_comp_proj, reassoc_of% hg])
    (by rw [reassoc_of% hg₀])
    (fun k => by rw [cylinderEdge_comp]; exact hk k)
  obtain ⟨m, hm₀, hm₁, hmi, hma⟩ := exists_transport_of_objects hq.hasForwardTransport i a H x₁
    rfl hx₁q (by rw [reassoc_of% hg]) hg.symm hx₁i hH hx₁a hg₀ (fun _ => hy _)
    (fun k => hU _ (hx₁k k))
  refine ⟨m, by rw [Category.comp_id, hm₀], hmi, hma, fun k => ?_⟩
  beta_reduce
  rw [← cylinderEdge_comp, hm₁]
  exact hx₁k k

include hq in
/-- An edge of vertical arrows with coCartesian edge of targets carries universal arrows to
universal arrows. -/
theorem isUniversalArrow_of_edge [Quasicategory S]
    (htransport : ∀ (k k' : K _⦋0⦌) (e : Edge k k')
        (x : (fibre p (u.app _ k) : SSet.{u}) _⦋0⦌)
        (a : Edge (X := (fibre q (u.app _ k) : SSet.{u})) ⟨y.app _ k, app_mem_fibre hu k⟩
          ((fibreMap U hp' _).app _ x))
        (x' : (fibre p (u.app _ k') : SSet.{u}) _⦋0⦌)
        (a' : Edge (X := (fibre q (u.app _ k') : SSet.{u})) ⟨y.app _ k', app_mem_fibre hu k'⟩
          ((fibreMap U hp' _).app _ x'))
        (f : Edge x.1 x'.1),
        IsUniversalArrow (fibreMap U hp' _) a → IsCoCartesianEdge p f.edge →
        p.app _ f.edge = u.app _ e.edge →
        HomotopyCategory.homMk (e.map y).toTruncated ≫
            HomotopyCategory.homMk (a'.map (fibre q (u.app _ k')).ι).toTruncated =
          HomotopyCategory.homMk (a.map (fibre q (u.app _ k)).ι).toTruncated ≫
            HomotopyCategory.homMk (f.map U).toTruncated →
        IsUniversalArrow (fibreMap U hp' _) a')
    {z z' : (vertArrows q y U) _⦋0⦌} (ee : Edge z z')
    (hee : IsCoCartesianEdge p ((π₁ q y U).app _ ee.edge))
    (hz : IsUniversalArrow (fibreMap U hp' _) (fibreArrow hp' hu z)) :
    IsUniversalArrow (fibreMap U hp' _) (fibreArrow hp' hu z') := by
  have := hq.1
  have : Quasicategory N := quasicategory_of_innerFibration q
  let f : Edge (fibreTarget hp' hu z).1 (fibreTarget hp' hu z').1 := ee.map (π₁ q y U)
  refine htransport _ _ (ee.map (π₀ q y U)) _ _ _ _ f hz hee ?_
    (homMk_square_of_edge ee _ _ rfl rfl)
  subst hp' hu
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app π₁_comp_eq _) ee.edge :)

variable (hedge : ∀ {z z' : (vertArrows q y U) _⦋0⦌} (ee : Edge z z'),
    IsCoCartesianEdge p ((π₁ q y U).app _ ee.edge) →
    IsUniversalArrow (fibreMap U hp' _) (fibreArrow hp' hu z) →
    IsUniversalArrow (fibreMap U hp' _) (fibreArrow hp' hu z'))

include hq hp hU hy hedge in
/-- A universal arrow is initial over its source. -/
theorem isInitialOver_of_isUniversalArrow [Quasicategory S] [Quasicategory K]
    (z : (vertArrows q y U) _⦋0⦌)
    (hz : IsUniversalArrow (fibreMap U hp' _) (fibreArrow hp' hu z)) :
    IsInitialOver (π₀ q y U) z := by
  have := hq.1
  have := hp.1
  have : InnerFibration (π₀ q y U) := by
    have : InnerFibration (U ≫ q) := hp'.symm ▸ hp.1
    exact innerFibration_π₀
  exact isInitialOver_of_isFibrewiseInitialOver (qY := 𝟙 K) (𝒴 := fun _ => True)
    (hasForwardTransport_source hp' hq hp hU hy)
    (fun A L i _ a H g hH hg hg₀ _ => ⟨H, Category.comp_id _, by rw [← hg, Category.comp_id],
      hH.trans (Category.comp_id _), fun _ => trivial⟩)
    (fun w => by rw [σ_naturality_apply]; exact isCoCartesianEdge_σ hp.1 _)
    (fun _ _ => trivial)
    (fun z' ee hee => isFibrewiseInitialOver_id_of_isUniversalArrow hp' hu z'
      (hedge ee hee hz))

include hq hp hU hy hedge in
/-- **Universal arrows at the points extend over the base.**  The vertical arrows out of `y`
have a section over `K` whose values are universal, hence initial, and whose targets send every
edge to a coCartesian edge. -/
theorem exists_section_isUniversalArrow [Quasicategory S] [Quasicategory K]
    (hfree : ∀ k, ∃ (x : (fibre p (u.app _ k) : SSet.{u}) _⦋0⦌)
      (a : Edge (X := (fibre q (u.app _ k) : SSet.{u})) ⟨y.app _ k, app_mem_fibre hu k⟩
        ((fibreMap U hp' _).app _ x)), IsUniversalArrow (fibreMap U hp' _) a) :
    ∃ σ : K ⟶ vertArrows q y U, σ ≫ π₀ q y U = 𝟙 K ∧
      (∀ k, IsInitialOver (π₀ q y U) (σ.app _ k)) ∧
      (∀ k, IsUniversalArrow (fibreMap U hp' _) (fibreArrow hp' hu (σ.app _ k))) ∧
      ∀ e, IsCoCartesianEdge p ((σ ≫ π₁ q y U).app _ e) := by
  have := hq.1
  have := hp.1
  have : InnerFibration (π₀ q y U) := by
    have : InnerFibration (U ≫ q) := hp'.symm ▸ hp.1
    exact innerFibration_π₀
  have : Quasicategory (vertArrows q y U) := quasicategory_of_innerFibration (π₀ q y U)
  have hm : ∀ k, ∃ z, (π₀ q y U).app _ z = k ∧
      IsUniversalArrow (fibreMap U hp' _) (fibreArrow hp' hu z) := fun k => by
    obtain ⟨x, a, ha⟩ := hfree k
    exact exists_fibreArrow_universal hp' hu k a ha
  choose m hm hma using hm
  have hio := isInitialOver_of_isUniversalArrow hp' hq hp hU hu hy hedge
  obtain ⟨σ, hσπ, hσm⟩ := IsInitialOver.exists_section m hm fun k => hio _ (hma k)
  have hσu : ∀ k, IsUniversalArrow (fibreMap U hp' _) (fibreArrow hp' hu (σ.app _ k)) :=
    fun k => (hσm k).symm ▸ hma k
  have hσi := fun k => hio _ (hσu k)
  refine ⟨σ, hσπ, hσi, hσu, fun e => ?_⟩
  let i : ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ Δ[0] := Subcomplex.ι _
  let a : (Δ[0] : SSet.{u}) ⟶ vertArrows q y U := SSet.const (σ.app _ (K.δ 1 e))
  let H : Δ[1] ⊗ (Δ[0] : SSet.{u}) ⟶ K := fst _ _ ≫ SSet.yonedaEquiv.symm e
  let g : (Δ[1] : SSet.{u}) ⊗ ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶
      vertArrows q y U :=
    { app := fun _ => ↾fun z => z.2.2.elim
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun z => z.2.2.elim }
  obtain ⟨l, hl, -, hla, hlk⟩ := hasForwardTransport_source hp' hq hp hU hy i a H g
    (by
      rw [Category.comp_id, lift_fst_assoc, const_comp, const_comp]
      congr 1
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hσπ _) (K.δ 1 e)).symm
      exact (δ_one_yonedaEquiv (SSet.yonedaEquiv.symm e)).symm.trans
        (congrArg _ (Equiv.apply_symm_apply _ _)))
    (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun z => z.2.2.elim))
    (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun z => z.2.elim))
    (fun k => k.2.elim)
  let o : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hd : (vertArrows q y U).δ 1 (cylinderEdge l o) = σ.app _ (K.δ 1 e) := by
    rw [δ_one_cylinderEdge, hla]
    exact const_app_vertex _ _
  refine IsInitialOver.isCoCartesianEdge_app_of_lift (π := π₀ q y U) hp.1 hσπ hσi e
    (cylinderEdge l o) hd ?_ (hlk o) ?_
  · rw [← cylinderEdge_comp, ← Category.comp_id (π₀ q y U), hl, cylinderEdge, ← Category.assoc,
      lift_fst, Category.id_comp, Equiv.apply_symm_apply]
  · exact hio _ (hedge (Edge.mk _ hd rfl) (hlk o) (hσu _))

end

end vertArrows

end InfinityCat
