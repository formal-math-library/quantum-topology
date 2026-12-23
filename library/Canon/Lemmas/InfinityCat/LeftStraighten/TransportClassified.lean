import Canon.Lemmas.InfinityCat.LeftStraighten.BoundaryMaps
import Canon.Lemmas.InfinityCat.LeftStraighten.Chains
import Canon.Lemmas.InfinityCat.LeftStraighten.Deformation

/-!
# Transports classify maps relative to the boundary

Let `p : E ⟶ S ⊗ Δ[m]` be a left fibration and let `ζ : X ⊗ out 0 ⟶ E` lie over the largest
elements of the chains and be bijective at the singleton of `0`.  For every left fibration
`q : Y ⟶ S`, maps over `S` from `E` to `Y` with parameters are then, relative to the part over
`∂Δ[m]` and up to homotopy, maps from `X ⊗ out 0` relative to the boundary of the cube of chains.

The proof is by induction on `m`.  The chains out of `0` in `Fin (m + 2)` are those in
`Fin (m + 1)` times the interval; at the end `0` the transport is one for the face opposite to the
last vertex, and at the end `1` it lands over the last vertex, in the horn `Λ[m + 1, last]`, from
which maps into `q` extend.

## Main definitions

* `InfinityCat.LeftStraighten.out.boundary m`, `InfinityCat.LeftStraighten.out.succIso m`.

## Main results

* `InfinityCat.LeftStraighten.mapsClassified_transport`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

namespace SSet.MapsClassified

variable {S Y E V V' : SSet.{u}} {q : Y ⟶ S}

/-- Classifying maps is invariant under isomorphisms of the classifying object. -/
theorem of_iso {π : E ⟶ S} {Eb : E.Subcomplex} {ζ : V ⟶ E} {Vb : V.Subcomplex}
    (h : MapsClassified q π Eb ζ Vb) (e : V' ≅ V) :
    MapsClassified q π Eb (e.hom ≫ ζ) (Vb.preimage e.hom) := by
  intro Z Z₀ a c ha hc hca
  have he : ∀ {d} (x : V'.obj d), e.inv.app d (e.hom.app d x) = x := fun {d} x ↦
    congrArg (fun φ : V' ⟶ V' ↦ φ.app d x) e.hom_inv_id
  have he' : ∀ {d} (x : V.obj d), e.hom.app d (e.inv.app d x) = x := fun {d} x ↦
    congrArg (fun φ : V ⟶ V ↦ φ.app d x) e.inv_hom_id
  obtain ⟨f, hf, hfa, H, hH, hH₀, hH₁, hHr⟩ := h Z Z₀ a ((e.inv ▷ Z) ≫ c) ha
    (by simp [hc])
    (fun d w hw hw' ↦ by
      have hz : (ζ ▷ Z).app d w = ((e.hom ≫ ζ) ▷ Z).app d (e.inv.app d w.1, w.2) :=
        Prod.ext (congrArg (ζ.app d) (he' w.1)).symm rfl
      refine (hca d (e.inv.app d w.1, w.2) ?_ (hz ▸ hw')).trans ?_
      · refine (Subcomplex.mem_unionProd_iff _ _ _).2
          (((Subcomplex.mem_unionProd_iff _ _ _).1 hw).imp id fun hv ↦ ?_)
        change e.hom.app d (e.inv.app d w.1) ∈ Vb.obj d
        rwa [he']
      · exact congrArg (a.app d) (Subtype.ext hz.symm))
  refine ⟨f, hf, hfa, ((e.hom ▷ Z) ▷ Δ[1]) ≫ H, ?_, ?_, ?_, ?_⟩
  · simp [hH]
  · rw [← Category.assoc, ι₀_comp, Category.assoc, hH₀, ← comp_whiskerRight_assoc, e.hom_inv_id,
      id_whiskerRight, Category.id_comp]
  · rw [← Category.assoc, ι₁_comp, Category.assoc, hH₁, ← comp_whiskerRight_assoc]
  · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨v, z⟩, hx⟩, τ⟩ ↦ ?_
    refine (congrArg (fun φ : (Vb.unionProd Z₀ : SSet.{u}) ⊗ Δ[1] ⟶ Y ↦
      φ.app d (⟨(e.hom.app d v, z), (Subcomplex.mem_unionProd_iff _ _ _).2
        ((Subcomplex.mem_unionProd_iff _ _ _).1 hx)⟩, τ)) hHr).trans ?_
    exact congrArg (fun v' ↦ c.app d (v', z)) (he v)

end SSet.MapsClassified

namespace InfinityCat.LeftStraighten

namespace out

variable {m : ℕ} {d : SimplexCategoryᵒᵖ}

/-- The chains out of `0` whose image in the cube lies in the boundary. -/
def boundary (m : ℕ) : (out.{u} (0 : Fin (m + 1))).Subcomplex :=
  (subsetCube.boundary m).preimage (toCube m)

/-- The chains out of `0` in `Fin (m + 2)` are those in `Fin (m + 1)` times the interval. -/
noncomputable def succIso (m : ℕ) :
    out.{u} (0 : Fin (m + 2)) ≅ out (0 : Fin (m + 1)) ⊗ Δ[1] :=
  cubeIso (m + 1) ≪≫ subsetCube.succIso m ≪≫ ((cubeIso m).symm ⊗ᵢ Iso.refl _)

theorem succIso_inv_app (t : (out.{u} (0 : Fin (m + 1))).obj d) (τ : (Δ[1] : SSet.{u}).obj d) :
    (succIso m).inv.app d (t, τ) =
      (ofCube (m + 1)).app d ((subsetCube.joinLast m).app d ((toCube m).app d t, τ)) :=
  rfl

/-- The members of the chain made of a chain and a simplex of the interval. -/
theorem mem_succIso_inv_iff (t : (out.{u} (0 : Fin (m + 1))).obj d)
    (τ : (Δ[1] : SSet.{u}).obj d) (j : Fin (d.unop.len + 1)) (k : Fin (m + 2)) :
    k ∈ mem ((succIso m).inv.app d (t, τ)) j ↔
      (∃ l ∈ mem t j, l.castSucc = k) ∨ (k = Fin.last (m + 1) ∧ stdSimplex.asOrderHom τ j = 1) := by
  rw [succIso_inv_app, mem_ofCube_iff]
  change (_ ∨ ∃ l ∈ subsetCube.extend _ _, _) ↔ _
  constructor
  · rintro (rfl | ⟨l, hl, rfl⟩)
    · exact Or.inl ⟨0, self_mem t j, rfl⟩
    · induction l using Fin.lastCases with
      | last => exact Or.inr ⟨Fin.succ_last m, subsetCube.last_mem_extend.1 hl⟩
      | cast c =>
        exact Or.inl ⟨c.succ, (mem_toCube_iff t j c).1 (subsetCube.castSucc_mem_extend.1 hl),
          (Fin.succ_castSucc c).symm⟩
  · rintro (⟨l, hl, rfl⟩ | ⟨rfl, hτ⟩)
    · obtain rfl | ⟨c, rfl⟩ := Fin.eq_zero_or_eq_succ l
      · exact Or.inl rfl
      · exact Or.inr ⟨c.castSucc, subsetCube.castSucc_mem_extend.2 ((mem_toCube_iff t j c).2 hl),
          Fin.succ_castSucc c⟩
    · exact Or.inr ⟨Fin.last m, subsetCube.last_mem_extend.2 hτ, Fin.succ_last m⟩

/-- At the end `0` the largest elements are those of the chain. -/
theorem maxHom_succIso_inv_zero (t : (out.{u} (0 : Fin (m + 1))).obj d) (j : Fin (d.unop.len + 1)) :
    maxHom ((succIso m).inv.app d (t, stdSimplex.const 1 0 d)) j = (maxHom t j).castSucc := by
  refine maxHom_eq _ ((mem_succIso_inv_iff _ _ _ _).2 (Or.inl ⟨_, maxHom_mem t j, rfl⟩))
    fun k hk ↦ ?_
  obtain ⟨l, hl, rfl⟩ | ⟨-, h⟩ := (mem_succIso_inv_iff _ _ _ _).1 hk
  · exact Fin.castSucc_le_castSucc_iff.2 (le_maxHom t hl)
  · exact absurd h (show ¬(0 : Fin 2) = 1 by decide)

/-- At the end `1` the largest element is the last vertex. -/
theorem maxHom_succIso_inv_one (t : (out.{u} (0 : Fin (m + 1))).obj d)
    (τ : (Δ[1] : SSet.{u}).obj d) (j : Fin (d.unop.len + 1))
    (hτ : stdSimplex.asOrderHom τ j = 1) :
    maxHom ((succIso m).inv.app d (t, τ)) j = Fin.last (m + 1) :=
  maxHom_eq _ ((mem_succIso_inv_iff _ _ _ _).2 (Or.inr ⟨rfl, hτ⟩)) fun _ _ ↦ Fin.le_last _

/-- The boundary is `∂ × Δ[1] ∪ out 0 × ∂Δ[1]`. -/
theorem boundary_succ (m : ℕ) :
    boundary.{u} (m + 1) = ((boundary m).unionProd ∂Δ[1]).preimage (succIso m).hom := by
  rw [boundary, subsetCube.boundary_succ_eq_preimage]
  ext d t
  refine (Subcomplex.mem_unionProd_iff _ _ _).trans
    (Iff.trans ?_ (Subcomplex.mem_unionProd_iff _ _ _).symm)
  refine or_congr Iff.rfl ?_
  exact (iff_of_eq (congrArg (fun y ↦ y ∈ (subsetCube.boundary m).obj d)
    (congrArg (fun φ : subsetCube.{u} m ⟶ subsetCube m ↦ φ.app d _) (cubeIso m).inv_hom_id))).symm

/-- The cube of chains out of `0` in `Fin 1` has empty boundary. -/
theorem boundary_zero : boundary.{u} 0 = ⊥ := by
  rw [boundary, subsetCube.boundary_zero]
  rfl

/-- A chain in the boundary avoids some vertex other than the last one after adding the last
coordinate. -/
theorem exists_maxHom_succIso_inv_ne (t : (out.{u} (0 : Fin (m + 1))).obj d)
    (ht : t ∈ (boundary m).obj d) (τ : (Δ[1] : SSet.{u}).obj d) :
    ∃ k, k ≠ Fin.last (m + 1) ∧
      ∀ j, maxHom ((succIso m).inv.app d (t, τ)) j ≠ k := by
  obtain ⟨c, -, hc⟩ | ⟨c, -, hc⟩ := subsetCube.mem_faces_iff.1 ht
  · refine ⟨c.succ.castSucc, Fin.castSucc_ne_last _, fun j h ↦ hc ?_⟩
    have hk := maxHom_mem ((succIso m).inv.app d (t, τ)) j
    rw [h] at hk
    obtain ⟨l, hl, hlk⟩ | ⟨h', -⟩ := (mem_succIso_inv_iff _ _ _ _).1 hk
    · obtain rfl := Fin.castSucc_injective _ hlk
      exact subsetCube.chain_mono _ (Fin.le_last j) ((mem_toCube_iff t j c).2 hl)
    · exact absurd h' (Fin.castSucc_ne_last _)
  · refine ⟨0, (Fin.succ_ne_zero (Fin.last m)).symm, fun j h ↦ ?_⟩
    have hk : c.succ.castSucc ∈ mem ((succIso m).inv.app d (t, τ)) j :=
      (mem_succIso_inv_iff _ _ _ _).2 (Or.inl ⟨c.succ, (mem_toCube_iff t j c).1
        (subsetCube.chain_mono _ (Fin.zero_le j) hc), rfl⟩)
    exact absurd (le_antisymm ((le_maxHom _ hk).trans h.le) (Fin.zero_le _))
      (by simp [Fin.succ_ne_zero])

end out

section Transport

variable {S E : SSet.{u}} {m : ℕ}

/-- The collapse of the last two vertices of `Δ[m + 1]`, a retraction of the face opposite to the
last vertex. -/
def collapseLast (m : ℕ) : (Δ[m + 1] : SSet.{u}) ⟶ Δ[m] :=
  SSet.stdSimplex.map (SimplexCategory.σ (Fin.last m))

/-- The face opposite to the last vertex. -/
noncomputable abbrev lastFace (m : ℕ) : (Δ[m + 1] : SSet.{u}).Subcomplex :=
  stdSimplex.face {Fin.last (m + 1)}ᶜ

/-- A simplex lies in the face opposite to the last vertex exactly when it avoids that vertex. -/
theorem mem_lastFace_iff {d : SimplexCategoryᵒᵖ} (x : (Δ[m + 1] : SSet.{u}).obj d) :
    x ∈ (lastFace m).obj d ↔ ∀ l, stdSimplex.asOrderHom x l ≠ Fin.last (m + 1) := by
  obtain ⟨d⟩ := d
  induction d using SimplexCategory.rec with | _ d
  simp [lastFace, stdSimplex.mem_face_iff]
  rfl

/-- The map over `S ⊗ Δ[m]` from the part over the face opposite to the last vertex. -/
noncomputable def faceProj (p : E ⟶ S ⊗ Δ[m + 1]) :
    (((lastFace m).preimage (p ≫ snd _ _) : E.Subcomplex) : SSet.{u}) ⟶ S ⊗ Δ[m] :=
  ((lastFace m).preimage (p ≫ snd _ _)).ι ≫ p ≫ (S ◁ collapseLast m)

/-- The vertices of a simplex collapsed from the face opposite to the last one. -/
theorem castSucc_collapseLast {d : SimplexCategoryᵒᵖ} {x : (Δ[m + 1] : SSet.{u}).obj d}
    (hx : x ∈ (lastFace m).obj d) (l : Fin (d.unop.len + 1)) :
    (stdSimplex.asOrderHom ((collapseLast m).app d x) l).castSucc = stdSimplex.asOrderHom x l := by
  obtain ⟨c, hc⟩ := Fin.exists_castSucc_eq.2 ((mem_lastFace_iff x).1 hx l)
  change ((Fin.last m).predAbove (stdSimplex.asOrderHom x l)).castSucc = _
  rw [← hc, Fin.predAbove_castSucc_of_le _ _ (Fin.le_last c)]

/-- The part of a left fibration over the face opposite to the last vertex is left over `Δ[m]`. -/
theorem leftFibrations_faceProj {p : E ⟶ S ⊗ Δ[m + 1]} (hp : SSet.leftFibrations p) :
    SSet.leftFibrations (faceProj p) := by
  intro A K i hi
  refine ⟨fun {top bot} sq ↦ ?_⟩
  let δ : (Δ[m] : SSet.{u}) ⟶ Δ[m + 1] := stdSimplex.δ (Fin.last (m + 1))
  let F : E.Subcomplex := (lastFace m).preimage (p ≫ snd _ _)
  have hδ : ∀ {d} (y : (Δ[m] : SSet.{u}).obj d) l,
      stdSimplex.asOrderHom (δ.app d y) l = (stdSimplex.asOrderHom y l).castSucc := fun {d} y l ↦ by
    change (Fin.last (m + 1)).succAbove (stdSimplex.asOrderHom y l) = _
    rw [Fin.succAbove_last]
  have := hp _ hi
  have sq' : CommSq (top ≫ F.ι) i p (bot ≫ (S ◁ δ)) := ⟨by
    refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun a ↦ ?_
    have h : (faceProj p).app d (top.app d a) = bot.app d (i.app d a) :=
      congrArg (fun φ : A ⟶ S ⊗ Δ[m] ↦ φ.app d a) sq.w
    change p.app d (top.app d a).1 = (S ◁ δ).app d (bot.app d (i.app d a))
    rw [← h]
    refine Prod.ext rfl (out.stdSimplex_ext fun l ↦ ?_)
    exact ((hδ _ l).trans (castSucc_collapseLast (top.app d a).2 l)).symm⟩
  have hl : Subcomplex.range sq'.lift ≤ F := by
    rintro d _ ⟨k, rfl⟩
    refine (mem_lastFace_iff _).2 fun l ↦ ?_
    have h : p.app d (sq'.lift.app d k) = (S ◁ δ).app d (bot.app d k) :=
      congrArg (fun φ : K ⟶ S ⊗ Δ[m + 1] ↦ φ.app d k) sq'.fac_right
    change stdSimplex.asOrderHom (p.app d (sq'.lift.app d k)).2 l ≠ _
    rw [h]
    exact (hδ _ l).trans_ne (Fin.castSucc_ne_last _)
  refine ⟨⟨⟨Subcomplex.lift sq'.lift hl, ?_, ?_⟩⟩⟩
  · rw [← cancel_mono F.ι, Category.assoc, Subcomplex.lift_ι, sq'.fac_left]
  · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun k ↦ ?_
    have h : p.app d (sq'.lift.app d k) = (S ◁ δ).app d (bot.app d k) :=
      congrArg (fun φ : K ⟶ S ⊗ Δ[m + 1] ↦ φ.app d k) sq'.fac_right
    change (S ◁ collapseLast m).app d (p.app d (sq'.lift.app d k)) = bot.app d k
    rw [h]
    refine Prod.ext rfl (out.stdSimplex_ext fun l ↦ ?_)
    change (Fin.last m).predAbove (stdSimplex.asOrderHom (δ.app d (bot.app d k).2) l) = _
    rw [hδ, Fin.predAbove_castSucc_of_le _ _ (Fin.le_last _)]

/-- **A transport classifies maps relative to the boundary.** -/
theorem mapsClassified_transport {Y : SSet.{u}} {q : Y ⟶ S} (hq : SSet.leftFibrations q)
    {p : E ⟶ S ⊗ Δ[m]} (hp : SSet.leftFibrations p) {X : SSet.{u}} {f : X ⟶ S}
    (ζ : X ⊗ out.{u} (0 : Fin (m + 1)) ⟶ E) (hζ : ζ ≫ p = f ⊗ₘ out.maxMap 0)
    (hbij : ∀ {d : SimplexCategoryᵒᵖ} (t : E.obj d), (p.app d t).2 = stdSimplex.const m 0 d →
      ∃! x, ζ.app d (x, out.single 0 d) = t) :
    SSet.MapsClassified q (p ≫ fst S Δ[m])
      ((∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).preimage (p ≫ snd S Δ[m])) ζ
      ((out.boundary m).preimage (snd _ _)) := by
  induction m generalizing E with
  | zero =>
    have h₁ : ∀ {d} (y : (Δ[0] : SSet.{u}).obj d), y = stdSimplex.const 0 0 d := fun y ↦
      out.stdSimplex_ext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _
    have h₂ : ∀ {d} (I : (out.{u} (0 : Fin 1)).obj d), I = out.single 0 d := fun I ↦
      out.eq_single I fun _ ↦ Subsingleton.elim (α := Fin 1) _ _
    have : IsIso ζ := by
      have : ∀ d, IsIso (ζ.app d) := fun d ↦ by
        rw [isIso_iff_bijective]
        refine ⟨fun ⟨x, I⟩ ⟨x', I'⟩ h ↦ ?_, fun t ↦ ?_⟩
        · rw [h₂ I, h₂ I'] at h ⊢
          exact congrArg (·, out.single 0 d) ((hbij _ (h₁ _)).unique rfl h.symm)
        · obtain ⟨x, hx, -⟩ := hbij t (h₁ _)
          exact ⟨(x, out.single 0 d), hx⟩
      exact NatIso.isIso_of_isIso_app _
    rw [SSet.boundary_zero, out.boundary_zero]
    exact MapsClassified.of_isIso q _ ζ
  | succ m ih =>
    let π := p ≫ fst S Δ[m + 1]
    let Eh : E.Subcomplex :=
      (Λ[m + 1, Fin.last (m + 1)] : (Δ[m + 1] : SSet.{u}).Subcomplex).preimage (p ≫ snd _ _)
    let Ef : E.Subcomplex := (lastFace m).preimage (p ≫ snd _ _)
    let e : X ⊗ out.{u} (0 : Fin (m + 2)) ≅ (X ⊗ out (0 : Fin (m + 1))) ⊗ Δ[1] :=
      whiskerLeftIso X (out.succIso m) ≪≫ (α_ _ _ _).symm
    let ζ' : (X ⊗ out (0 : Fin (m + 1))) ⊗ Δ[1] ⟶ E := e.inv ≫ ζ
    have hζ' : ∀ {d} (x : X.obj d) (t : (out.{u} (0 : Fin (m + 1))).obj d)
        (τ : (Δ[1] : SSet.{u}).obj d), p.app d (ζ'.app d ((x, t), τ)) =
          (f.app d x, (out.maxMap 0).app d ((out.succIso m).inv.app d (t, τ))) :=
      fun {d} x t τ ↦ congrArg (fun φ : X ⊗ out.{u} (0 : Fin (m + 2)) ⟶ S ⊗ Δ[m + 1] ↦
        φ.app d (x, (out.succIso m).inv.app d (t, τ))) hζ
    have hmem₀ : Subcomplex.range (ι₀ ≫ ζ') ≤ Ef := by
      rintro d _ ⟨⟨x, t⟩, rfl⟩
      refine (mem_lastFace_iff _).2 fun l ↦ ?_
      change stdSimplex.asOrderHom (p.app d (ζ'.app d ((x, t), stdSimplex.const 1 0 d))).2 l ≠ _
      rw [hζ']
      exact (out.maxHom_succIso_inv_zero t l).trans_ne (Fin.castSucc_ne_last _)
    let ζ₀ : X ⊗ out (0 : Fin (m + 1)) ⟶ Ef := Subcomplex.lift _ hmem₀
    have hπ : ζ' ≫ π = fst _ _ ≫ ι₀ ≫ ζ' ≫ π :=
      SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨x, t⟩, τ⟩ ↦ by
        change (p.app d (ζ'.app d ((x, t), τ))).1 =
          (p.app d (ζ'.app d ((x, t), stdSimplex.const 1 0 d))).1
        rw [hζ', hζ']
    have hEh : ((out.boundary m).preimage (snd X _)).unionProd (stdSimplex.face {1}) ≤
        Eh.preimage ζ' := by
      rintro d ⟨⟨x, t⟩, τ⟩ h
      change (p.app d (ζ'.app d ((x, t), τ))).2 ∈
        (Λ[m + 1, Fin.last (m + 1)] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj d
      rw [hζ', mem_horn_iff, Set.ne_univ_iff_exists_notMem]
      obtain ⟨k, hk, hk'⟩ : ∃ k, k ≠ Fin.last (m + 1) ∧
          ∀ j, out.maxHom ((out.succIso m).inv.app d (t, τ)) j ≠ k := by
        obtain hτ | ht := (Subcomplex.mem_unionProd_iff _ _ _).1 h
        · refine ⟨0, (Fin.succ_ne_zero (Fin.last m)).symm, fun j ↦ ?_⟩
          rw [out.maxHom_succIso_inv_one t τ j ((mem_face_singleton_iff _ _).1 hτ j)]
          exact Fin.succ_ne_zero (Fin.last m)
        · exact out.exists_maxHom_succIso_inv_ne t ht τ
      exact ⟨k, fun hk'' ↦ hk''.elim (fun ⟨j, hj⟩ ↦ hk' j hj) fun h ↦ hk h⟩
    have hf₀ : ζ₀ ≫ faceProj p = f ⊗ₘ out.maxMap 0 :=
      SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ ↦ by
        change (S ◁ collapseLast m).app d
          (p.app d (ζ'.app d ((x, t), stdSimplex.const 1 0 d))) = _
        rw [hζ']
        refine Prod.ext rfl (out.stdSimplex_ext fun l ↦ ?_)
        change (Fin.last m).predAbove (out.maxHom _ l) = out.maxHom t l
        rw [out.maxHom_succIso_inv_zero, Fin.predAbove_castSucc_of_le _ _ (Fin.le_last _)]
    have hsingle : ∀ d, (out.succIso m).inv.app d
        (out.single 0 d, stdSimplex.const.{u} 1 0 d) = out.single 0 d := fun d ↦
      out.eq_single _ fun j ↦ (out.maxHom_succIso_inv_zero _ j).trans
        (congrArg Fin.castSucc (Finset.max'_singleton (0 : Fin (m + 1))))
    have hbij₀ : ∀ {d : SimplexCategoryᵒᵖ} (t : (Ef : SSet.{u}).obj d),
        ((faceProj p).app d t).2 = stdSimplex.const m 0 d →
          ∃! x, ζ₀.app d (x, out.single 0 d) = t := fun {d} t ht ↦ by
      have h₀ : (p.app d t.1).2 = stdSimplex.const (m + 1) 0 d :=
        out.stdSimplex_ext fun l ↦ (castSucc_collapseLast t.2 l).symm.trans
          (congrArg (fun y ↦ (stdSimplex.asOrderHom y l).castSucc) ht)
      have e₀ : ∀ x, (ζ₀.app d (x, out.single 0 d)).1 = ζ.app d (x, out.single 0 d) := fun x ↦
        congrArg (fun I ↦ ζ.app d (x, I)) (hsingle d)
      obtain ⟨x, hx, hu⟩ := hbij t.1 h₀
      exact ⟨x, Subtype.ext ((e₀ x).trans hx), fun x' hx' ↦
        hu x' ((e₀ x').symm.trans (congrArg Subtype.val hx'))⟩
    have key := ih (leftFibrations_faceProj hp) ζ₀ hf₀ hbij₀
    have hb : (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).preimage (faceProj p ≫ snd _ _) =
        Eh.preimage Ef.ι := by
      ext d t
      change (collapseLast m).app d (p.app d t.1).2 ∈ (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).obj d ↔
        (p.app d t.1).2 ∈
          (Λ[m + 1, Fin.last (m + 1)] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj d
      rw [mem_horn_iff, Set.ne_univ_iff_exists_notMem]
      constructor
      · intro h
        obtain ⟨k, hk⟩ := not_forall.1 h
        refine ⟨k.castSucc, fun h' ↦ h'.elim (fun ⟨l, hl⟩ ↦ hk ⟨l, ?_⟩)
          fun h'' ↦ Fin.castSucc_ne_last k h''⟩
        exact Fin.castSucc_injective _ ((castSucc_collapseLast t.2 l).trans hl)
      · rintro ⟨k, hk⟩ h
        simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, not_or, not_exists] at hk
        obtain ⟨c, rfl⟩ := Fin.exists_castSucc_eq.2 hk.2
        obtain ⟨l, hl⟩ := h c
        exact hk.1 l ((castSucc_collapseLast t.2 l).symm.trans (congrArg Fin.castSucc hl))
    rw [hb] at key
    have hext : ∀ (Z : SSet.{u}) (Z₀ : Z.Subcomplex) (a : (Eh.unionProd Z₀ : SSet.{u}) ⟶ Y),
        a ≫ q = (Eh.unionProd Z₀).ι ≫ fst E Z ≫ π →
          ∃ b : E ⊗ Z ⟶ Y, b ≫ q = fst E Z ≫ π ∧ (Eh.unionProd Z₀).ι ≫ b = a :=
      fun Z Z₀ a ha ↦ hq.exists_extension_lastVertex hp Z₀ _
        (Or.inr ⟨Nat.succ_pos m, rfl⟩) a ha
    have hsup : (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).preimage (p ≫ snd _ _) =
        Eh ⊔ Ef := by
      ext d t
      change (p.app d t).2 ∈ (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj d ↔
        (p.app d t).2 ∈ (Λ[m + 1, Fin.last (m + 1)] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj d ∨
          (p.app d t).2 ∈ (lastFace m).obj d
      rw [mem_horn_iff, Set.ne_univ_iff_exists_notMem]
      constructor
      · intro h
        obtain ⟨k, hk⟩ := not_forall.1 h
        by_cases hk' : k = Fin.last (m + 1)
        · exact Or.inr ((mem_lastFace_iff _).2 fun l hl ↦ hk ⟨l, hl.trans hk'.symm⟩)
        · exact Or.inl ⟨k, fun h' ↦ h'.elim hk hk'⟩
      · rintro (⟨k, hk⟩ | h') h
        · exact hk (Or.inl (h k))
        · obtain ⟨l, hl⟩ := h (Fin.last (m + 1))
          exact (mem_lastFace_iff _).1 h' l hl
    have hV : (out.boundary (m + 1)).preimage (snd X _) =
        (((out.boundary m).preimage (snd X _)).unionProd ∂Δ[1]).preimage e.hom := by
      rw [out.boundary_succ]
      ext d z
      exact (Subcomplex.mem_unionProd_iff _ _ _).trans
        (Subcomplex.mem_unionProd_iff ((out.boundary m).preimage (snd X _)) ∂Δ[1]
          (e.hom.app d z)).symm
    rw [hsup, hV]
    have := (MapsClassified.prism hq (π := π) (Eh := Eh) (Ef := Ef) (ζ := ζ') (ζ₀ := ζ₀) hπ hEh
      (Subcomplex.lift_ι _ _) hext key).of_iso e
    rwa [e.hom_inv_id_assoc] at this

end Transport

end InfinityCat.LeftStraighten
