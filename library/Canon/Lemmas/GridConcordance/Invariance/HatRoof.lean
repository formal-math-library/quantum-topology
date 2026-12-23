/-
The hat complexes of two grid diagrams of one knot under a common roof.
-/
import Canon.Grid.HatTau
import Canon.Lemmas.Grid.HatTauInvariant
import Canon.Lemmas.GridConcordance.Invariance.LevelQuasiIso

/-!
# A roof over the hat complexes of quasi-isomorphic grid complexes

A quasi-isomorphism of the grid complexes of two diagrams of knots gives a complex, the cone of the
variable of the middle complex, with level quasi-isomorphisms to both complexes
`Ĉ = C⁻ / U C⁻`, filtered by `Grid.Diagram.IsHatTau.level` and graded by the images of the Maslov
pieces.

## Main results

* `GridConcordance.exists_hatRoof`: the roof, for diagrams with quasi-isomorphic grid complexes.
* `GridConcordance.exists_hatRoof_of_lMoveEquiv`: for diagrams of knots related by grid moves,
  with the variables of any two columns.
-/

namespace GridConcordance

open Grid

variable {n n' : ℕ}

variable {G : Diagram n} {f : G.Component ≃ Fin 1} {w : Fin 1 → Fin n}

/-- The projection of the cone of a variable onto the hat complex is a level
quasi-isomorphism. -/
private theorem isLevelQuasiIso_cone_mkQ (f : G.Component ≃ Fin 1) (i : Fin n) :
    IsLevelQuasiIso (fun e => ((G.maslovPiece (ZMod 2) (e + 1)).toAddSubgroup).prod
        (G.maslovPiece (ZMod 2) e).toAddSubgroup)
      (fun s => ((G.alexanderFiltration (ZMod 2) fun _ => ((s + 1 : ℤ) : ℚ)).prod
        (G.alexanderFiltration (ZMod 2) fun _ => (s : ℚ))).toAddSubgroup)
      (coneDifferential (G.differential (ZMod 2) fun _ => 1) (G.differential (ZMod 2) fun _ => 1)
        (LinearMap.lsmul (MvPolynomial (Fin n) (ZMod 2)) _ (MvPolynomial.X i))).toAddMonoidHom
      (fun e => (G.maslovPiece (ZMod 2) e).toAddSubgroup.map
        (Diagram.IsHatTau.varMultiples n i).mkQ.toAddMonoidHom)
      (fun s => (Diagram.IsHatTau.level G i s).toAddSubgroup)
      (Diagram.IsHatTau.differential G i).toAddMonoidHom
      ((Diagram.IsHatTau.varMultiples n i).mkQ ∘ₗ LinearMap.snd _ _ _).toAddMonoidHom := by
  set d := G.differential (ZMod 2) fun _ => 1 with hd
  set U : MvPolynomial (Fin n) (ZMod 2) := MvPolynomial.X i with hU
  have hC := G.isFilteredComplex_labelled f
    (Grid.isSignFunction_of_two_eq_zero (rfl : (2 : ZMod 2) = 0) fun _ => 1)
  have hind := ((GradedModule.isInternal_addSubgroup_iff _).1 hC.grade_isInternal).1
  have hdd : ∀ z, d (d z) = 0 := fun z => LinearMap.congr_fun hC.d_comp_d z
  have hneg : ∀ z : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2), -z = z :=
    fun z => neg_eq_of_add_eq_zero_left (ZModModule.add_self z)
  have hX : ∀ e a, a ∈ (G.maslovPiece (ZMod 2) (e + 1)).toAddSubgroup →
      U • a ∈ (G.maslovPiece (ZMod 2) (e - 1)).toAddSubgroup := fun e a ha => by
    have h := hC.X_smul_mem_grade i (e + 1) a ha
    rwa [show e + 1 - 2 = e - 1 by ring] at h
  have hinj : ∀ z : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2), U • z = 0 → z = 0 :=
    fun z => Diagram.eq_zero_of_X_smul_eq_zero (ZMod 2) i
  have hstrict : ∀ (s : ℤ) z, U • z ∈ G.alexanderFiltration (ZMod 2) (fun _ => (s : ℚ)) →
      z ∈ G.alexanderFiltration (ZMod 2) fun _ => ((s + 1 : ℤ) : ℚ) := fun s z hz => by
    refine G.alexanderFiltration_mono (ZMod 2) (fun c => ?_)
      (G.mem_alexanderFiltration_of_X_smul_mem (ZMod 2) i hz)
    rw [Pi.add_apply, f.injective (Subsingleton.elim (f c) (f (G.comp i))), Pi.single_eq_same]
    push_cast
    exact le_rfl
  have hoth : ∀ (e : ℤ) z, z ∈ otherDegrees (fun e => (G.maslovPiece (ZMod 2) e).toAddSubgroup) e →
      U • z ∈ otherDegrees (fun e => (G.maslovPiece (ZMod 2) e).toAddSubgroup) (e + -2) :=
    fun e z hz => map_mem_otherDegrees
      (g' := fun e => (G.maslovPiece (ZMod 2) e).toAddSubgroup)
      (DistribSMul.toAddMonoidHom (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) U)
      (-2) (fun e' x hx => by rw [← sub_eq_add_neg]; exact hC.X_smul_mem_grade i e' x hx) hz
  -- an element of the level whose class is homogeneous has a homogeneous representative there
  have hlift : ∀ (s e : ℤ) q,
      q ∈ (Diagram.IsHatTau.level G i s).toAddSubgroup →
      q ∈ (G.maslovPiece (ZMod 2) e).toAddSubgroup.map
        (Diagram.IsHatTau.varMultiples n i).mkQ.toAddMonoidHom →
      ∃ b ∈ G.alexanderFiltration (ZMod 2) (fun _ => (s : ℚ)),
        b ∈ G.maslovPiece (ZMod 2) e ∧ (Diagram.IsHatTau.varMultiples n i).mkQ b = q := by
    rintro s e q ⟨b₁, hb₁, hq₁⟩ ⟨b₂, hb₂, hq₂⟩
    obtain ⟨c, hc⟩ : ∃ c, U • c = b₂ - b₁ :=
      (Submodule.Quotient.eq (Diagram.IsHatTau.varMultiples n i)).1 (hq₂.trans hq₁.symm)
    obtain ⟨y, hy, hye, hyo⟩ :=
      exists_mem_sub_mem_otherDegrees (hC.level_le_iSup_inf_grade fun _ => (s : ℚ)) e hb₁
    obtain ⟨c', -, hce, hco⟩ := exists_mem_sub_mem_otherDegrees (L := ⊤)
      (g := fun e => (G.maslovPiece (ZMod 2) e).toAddSubgroup)
      (by simp only [top_inf_eq]; exact hC.iSup_grade.ge) (e + 2) (x := c) trivial
    refine ⟨y, hy, hye, hq₂ ▸ ((Submodule.Quotient.eq _).2 ⟨-c', ?_⟩)⟩
    have hUc : U • c' ∈ (G.maslovPiece (ZMod 2) e).toAddSubgroup := by
      have h := hC.X_smul_mem_grade i (e + 2) c' hce
      rwa [show e + 2 - 2 = e by ring] at h
    have h0 : b₂ - y - U • c' = 0 := by
      refine eq_zero_of_mem_otherDegrees hind (sub_mem (sub_mem hb₂ hye) hUc) ?_
      have h1 := hoth _ _ hco
      rw [show e + 2 + -2 = e by ring] at h1
      have h2 := add_mem hyo h1
      convert h2 using 1
      change b₂ - y - U • c' = b₁ - y + U • (c - c')
      rw [smul_sub, hc]
      abel
    change U • -c' = y - b₂
    rw [smul_neg, ← neg_sub b₂ y, ← sub_eq_zero.1 h0]
  refine ⟨fun e a ha => ⟨a.2, ha.2, rfl⟩, fun s a ha => ⟨a.2, ha.2, rfl⟩, fun a => ?_,
    fun s e m hm hme hdm hq => ?_, fun s e q hq hqe hdq => ?_⟩
  · change Submodule.Quotient.mk (U • a.1 - d a.2) =
      (Submodule.Quotient.mk (d a.2) : _ ⧸ Diagram.IsHatTau.varMultiples n i)
    rw [Submodule.Quotient.eq]
    exact ⟨a.1, by
      change U • a.1 = U • a.1 - d a.2 - d a.2
      rw [sub_sub, ZModModule.add_self, sub_zero]⟩
  · obtain ⟨a, b⟩ := m
    obtain ⟨ha, hb⟩ := hm
    obtain ⟨hae, hbe⟩ := hme
    obtain ⟨q, hql, hqg, hdq⟩ := hq
    obtain ⟨b', hb'l, hb'g, rfl⟩ := hlift s (e + 1) q hql hqg
    obtain ⟨c, hc⟩ : ∃ c, U • c = d b' - b := (Submodule.Quotient.eq _).1 hdq
    obtain ⟨c', -, hce, hco⟩ := exists_mem_sub_mem_otherDegrees (L := ⊤)
      (g := fun e => (G.maslovPiece (ZMod 2) e).toAddSubgroup)
      (by simp only [top_inf_eq]; exact hC.iSup_grade.ge) (e + 1 + 1) (x := c) trivial
    have hdb'g : d b' ∈ (G.maslovPiece (ZMod 2) e).toAddSubgroup := by
      have h := hC.d_mem_grade (e + 1) b' hb'g
      rwa [add_sub_cancel_right] at h
    have hc' : U • c' = d b' - b := by
      refine (sub_eq_zero.1 (eq_zero_of_mem_otherDegrees hind (e := e)
        (sub_mem ?_ (sub_mem hdb'g hbe)) ?_))
      · have h := hC.X_smul_mem_grade i _ c' hce
        rwa [show e + 1 + 1 - 2 = e by ring] at h
      · have h1 := neg_mem (hoth _ _ hco)
        rw [show e + 1 + 1 + -2 = e by ring] at h1
        convert h1 using 1
        change U • c' - (d b' - b) = -(U • (c - c'))
        rw [smul_sub, hc, neg_sub]
    have hcl : c' ∈ G.alexanderFiltration (ZMod 2) fun _ => ((s + 1 : ℤ) : ℚ) :=
      hstrict s c' (hc'.symm ▸ sub_mem (hC.d_mem_level (fun _ => (s : ℚ)) b' hb'l) hb)
    have hUa : U • a = d b := sub_eq_zero.1 (congrArg Prod.snd hdm)
    refine ⟨(c', b'), ⟨hcl, hb'l⟩, ⟨hce, hb'g⟩, Prod.ext (sub_eq_zero.1 (hinj _ ?_)) ?_⟩
    · change U • (d c' - a) = 0
      rw [smul_sub, ← map_smul, hc', map_sub, hdd, hUa, zero_sub, sub_eq_zero, hneg]
    · change U • c' - d b' = b
      rw [hc', sub_sub_cancel_left, hneg]
  · obtain ⟨b, hbl, hbe, rfl⟩ := hlift s e q hq hqe
    obtain ⟨c, hc⟩ : ∃ c, U • c = d b := (Submodule.Quotient.mk_eq_zero _).1 hdq
    obtain ⟨c', -, hce, hco⟩ := exists_mem_sub_mem_otherDegrees (L := ⊤)
      (g := fun e => (G.maslovPiece (ZMod 2) e).toAddSubgroup)
      (by simp only [top_inf_eq]; exact hC.iSup_grade.ge) (e + 1) (x := c) trivial
    have hc' : U • c' = d b := by
      refine (sub_eq_zero.1 (eq_zero_of_mem_otherDegrees hind (e := e - 1)
        (sub_mem (hX e c' hce) (hC.d_mem_grade e b hbe)) ?_))
      have h1 := neg_mem (hoth _ _ hco)
      rw [show e + 1 + -2 = e - 1 by ring] at h1
      convert h1 using 1
      change U • c' - d b = -(U • (c - c'))
      rw [smul_sub, hc, neg_sub]
    have hcl := hstrict s c' (hc'.symm ▸ hC.d_mem_level (fun _ => (s : ℚ)) b hbl)
    refine ⟨(c', b), ⟨hcl, hbl⟩, ⟨hce, hbe⟩, Prod.ext (hinj _ ?_) ?_, 0, zero_mem _, zero_mem _,
      ?_⟩
    · change U • d c' = 0
      rw [← map_smul, hc', hdd]
    · change U • c' - d b = 0
      rw [hc', sub_self]
    · rw [map_zero]
      exact (sub_self _).symm

variable {C : Type} [AddCommGroup C] [Module (MvPolynomial (Fin 1) (ZMod 2)) C]
  {gradeC : ℤ → AddSubgroup C} {levelC : (Fin 1 → ℚ) → Submodule (MvPolynomial (Fin 1) (ZMod 2)) C}
  {dC : C →ₗ[MvPolynomial (Fin 1) (ZMod 2)] C}
  {χ : C →ₛₗ[(MvPolynomial.rename w : MvPolynomial (Fin 1) (ZMod 2) →ₐ[ZMod 2]
    MvPolynomial (Fin n) (ZMod 2)).toRingHom]
      (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2))}

/-- The levels of the cone of the variable of a filtered complex in one variable are sums of their
homogeneous parts. -/
private theorem cone_level_le (hC : IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ))
    gradeC levelC dC) (s : ℤ) :
    ((levelC fun _ => ((s + 1 : ℤ) : ℚ)).prod (levelC fun _ => (s : ℚ))).toAddSubgroup ≤
      ⨆ e, ((levelC fun _ => ((s + 1 : ℤ) : ℚ)).prod (levelC fun _ => (s : ℚ))).toAddSubgroup ⊓
        (gradeC (e + 1)).prod (gradeC e) :=
  prod_le_iSup_inf_prod (Equiv.addRight (1 : ℤ)) (hC.level_le_iSup_inf_grade _)
    (hC.level_le_iSup_inf_grade _)

/-- The levels of the cone of the variable of the grid complex of a knot are sums of their
homogeneous parts. -/
private theorem cone_alexanderFiltration_le (f : G.Component ≃ Fin 1) (s : ℤ) :
    ((G.alexanderFiltration (ZMod 2) fun _ => ((s + 1 : ℤ) : ℚ)).prod
      (G.alexanderFiltration (ZMod 2) fun _ => (s : ℚ))).toAddSubgroup ≤
      ⨆ e, ((G.alexanderFiltration (ZMod 2) fun _ => ((s + 1 : ℤ) : ℚ)).prod
        (G.alexanderFiltration (ZMod 2) fun _ => (s : ℚ))).toAddSubgroup ⊓
        ((G.maslovPiece (ZMod 2) (e + 1)).toAddSubgroup).prod
          (G.maslovPiece (ZMod 2) e).toAddSubgroup :=
  have hG := G.isFilteredComplex_labelled f
    (Grid.isSignFunction_of_two_eq_zero (rfl : (2 : ZMod 2) = 0) fun _ => 1)
  prod_le_iSup_inf_prod (Equiv.addRight (1 : ℤ))
    (hG.level_le_iSup_inf_grade fun _ => ((s + 1 : ℤ) : ℚ))
    (hG.level_le_iSup_inf_grade fun _ => (s : ℚ))

/-- A quasi-isomorphism onto a grid complex is one of the cones of the variables. -/
private theorem isLevelQuasiIso_cone_map
    (hC : IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ)) gradeC levelC dC)
    (hχ : IsFilteredQuasiIso gradeC levelC dC
      (fun e => (G.maslovPiece (ZMod 2) e).toAddSubgroup)
      (fun s : Fin 1 → ℚ => G.alexanderFiltration (ZMod 2) fun c => s (f c))
      (G.differential (ZMod 2) fun _ => 1) χ) :
    IsLevelQuasiIso (fun e => (gradeC (e + 1)).prod (gradeC e))
      (fun s : ℤ => ((levelC fun _ => ((s + 1 : ℤ) : ℚ)).prod
        (levelC fun _ => (s : ℚ))).toAddSubgroup)
      (coneDifferential dC dC
        (LinearMap.lsmul (MvPolynomial (Fin 1) (ZMod 2)) C (MvPolynomial.X 0))).toAddMonoidHom
      (fun e => ((G.maslovPiece (ZMod 2) (e + 1)).toAddSubgroup).prod
        (G.maslovPiece (ZMod 2) e).toAddSubgroup)
      (fun s => ((G.alexanderFiltration (ZMod 2) fun _ => ((s + 1 : ℤ) : ℚ)).prod
        (G.alexanderFiltration (ZMod 2) fun _ => (s : ℚ))).toAddSubgroup)
      (coneDifferential (G.differential (ZMod 2) fun _ => 1) (G.differential (ZMod 2) fun _ => 1)
        (LinearMap.lsmul (MvPolynomial (Fin n) (ZMod 2)) _
          (MvPolynomial.X (w 0)))).toAddMonoidHom
      (χ.toAddMonoidHom.prodMap χ.toAddMonoidHom) := by
  have hG := G.isFilteredComplex_labelled f
    (Grid.isSignFunction_of_two_eq_zero (rfl : (2 : ZMod 2) = 0) fun _ => 1)
  have hcC := isFilteredComplex_cone_X hC 0
  have hcG := isFilteredComplex_cone_X hG (w 0)
  obtain ⟨hgr, hlev, hd, hbij⟩ := hχ
  beta_reduce at hlev hbij
  have hw : ∀ c, χ ((MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) • c) =
      (MvPolynomial.X (w 0) : MvPolynomial (Fin n) (ZMod 2)) • χ c := fun c => by
    rw [map_smulₛₗ]
    congr 1
    exact MvPolynomial.rename_X w 0
  have hlC : ∀ (s : ℤ), ∀ c ∈ levelC (fun _ => ((s + 1 : ℤ) : ℚ)),
      (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) • c ∈ levelC fun _ => (s : ℚ) := by
    intro s c hc
    refine hC.level_mono _ _ (fun i => ?_) (hC.X_smul_mem_level 0 _ c hc)
    rw [Subsingleton.elim i 0, Pi.sub_apply, Pi.single_eq_same]
    push_cast
    linarith
  have hlG : ∀ (s : ℤ), ∀ a ∈ G.alexanderFiltration (ZMod 2) (fun _ => ((s + 1 : ℤ) : ℚ)),
      (MvPolynomial.X (w 0) : MvPolynomial (Fin n) (ZMod 2)) • a ∈
        G.alexanderFiltration (ZMod 2) fun _ => (s : ℚ) := by
    intro s a ha
    refine G.alexanderFiltration_mono (ZMod 2) (fun c => ?_)
      (G.X_smul_mem_alexanderFiltration (ZMod 2) (w 0) ha)
    rw [Pi.sub_apply, f.injective (Subsingleton.elim (f c) (f (G.comp (w 0)))), Pi.single_eq_same]
    push_cast
    linarith
  have hdφ : ∀ c : C × C, χ.toAddMonoidHom.prodMap χ.toAddMonoidHom
      (coneDifferential dC dC
        (LinearMap.lsmul (MvPolynomial (Fin 1) (ZMod 2)) C (MvPolynomial.X 0)) c) =
      coneDifferential (G.differential (ZMod 2) fun _ => 1) (G.differential (ZMod 2) fun _ => 1)
        (LinearMap.lsmul (MvPolynomial (Fin n) (ZMod 2)) _ (MvPolynomial.X (w 0)))
        (χ.toAddMonoidHom.prodMap χ.toAddMonoidHom c) := fun c => by
    refine Prod.ext (hd c.1) ?_
    change χ ((MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) • c.1 - dC c.2) =
      (MvPolynomial.X (w 0) : MvPolynomial (Fin n) (ZMod 2)) • χ c.1 -
        G.differential (ZMod 2) (fun _ => 1) (χ c.2)
    rw [map_sub, hw, hd]
  have key := fun s : ℤ => bijective_cone_of_bijective (dA := dC.toAddMonoidHom)
    (dB := (G.differential (ZMod 2) fun _ => 1).toAddMonoidHom) (φ := χ.toAddMonoidHom)
    (u := DistribSMul.toAddMonoidHom C (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)))
    (v := DistribSMul.toAddMonoidHom _ (MvPolynomial.X (w 0) : MvPolynomial (Fin n) (ZMod 2)))
    (L₁ := (levelC fun _ => ((s + 1 : ℤ) : ℚ)).toAddSubgroup)
    (L₀ := (levelC fun _ => (s : ℚ)).toAddSubgroup)
    (M₁ := (G.alexanderFiltration (ZMod 2) fun _ => ((s + 1 : ℤ) : ℚ)).toAddSubgroup)
    (M₀ := (G.alexanderFiltration (ZMod 2) fun _ => (s : ℚ)).toAddSubgroup)
    hd hw (fun c => map_smul dC _ c)
    (fun a => map_smul (G.differential (ZMod 2) fun _ => 1) _ a)
    (hlC s) (hlG s) (hlev fun _ => ((s + 1 : ℤ) : ℚ)) (hlev fun _ => (s : ℚ))
    (hbij fun _ => ((s + 1 : ℤ) : ℚ)).1 (hbij fun _ => (s : ℚ)).1
    (hbij fun _ => ((s + 1 : ℤ) : ℚ)).2 (hbij fun _ => (s : ℚ)).2
  refine IsLevelQuasiIso.of_inhomogeneous
    ((GradedModule.isInternal_addSubgroup_iff _).1 hcC.grade_isInternal).1
    ((GradedModule.isInternal_addSubgroup_iff _).1 hcG.grade_isInternal).1
    (cone_level_le hC) (cone_alexanderFiltration_le f) hcC.d_mem_grade hcG.d_mem_grade
    (fun e c hc => ⟨hgr _ _ hc.1, hgr _ _ hc.2⟩)
    (fun s c hc => ⟨hlev (fun _ => ((s + 1 : ℤ) : ℚ)) c.1 hc.1,
      hlev (fun _ => (s : ℚ)) c.2 hc.2⟩) hdφ ?_ ?_
  · rintro s ⟨a, b⟩ ⟨ha, hb⟩ hdab ⟨⟨p, q⟩, ⟨hp, hq⟩, hpq⟩
    obtain ⟨a', ha', b', hb', h1, h2⟩ := (key s).1 a ha b hb (congrArg Prod.fst hdab)
      (congrArg Prod.snd hdab) ⟨p, hp, q, hq, congrArg Prod.fst hpq, congrArg Prod.snd hpq⟩
    exact ⟨(a', b'), ⟨ha', hb'⟩, Prod.ext h1 h2⟩
  · rintro s ⟨p, q⟩ ⟨hp, hq⟩ hdpq
    obtain ⟨a, ha, b, hb, h1, h2, p', hp', q', hq', h3, h4⟩ :=
      (key s).2 p hp q hq (congrArg Prod.fst hdpq) (congrArg Prod.snd hdpq)
    exact ⟨(a, b), ⟨ha, hb⟩, Prod.ext h1 h2, (p', q'), ⟨hp', hq'⟩, Prod.ext h3 h4⟩

/-- **A roof over two hat complexes.**  If the grid complexes of two diagrams are quasi-isomorphic,
a complex over the field with two elements with increasing levels maps to both hat complexes by
level quasi-isomorphisms. -/
theorem exists_hatRoof {G' : Diagram n'} {m : Fin 1 → Fin n} {m' : Fin 1 → Fin n'}
    {e : G.Component ≃ Fin 1} {e' : G'.Component ≃ Fin 1}
    (h : G.FilteredEquiv (ZMod 2) G' m m' e e' (fun _ => 1) (fun _ => 1)) :
    ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Module (ZMod 2) Q) (gQ LQ : ℤ → AddSubgroup Q)
      (dQ : Q →+ Q),
      Monotone LQ ∧
      (∃ φ, IsLevelQuasiIso gQ LQ dQ
        (fun e => (G.maslovPiece (ZMod 2) e).toAddSubgroup.map
          (Diagram.IsHatTau.varMultiples n (m 0)).mkQ.toAddMonoidHom)
        (fun s => (Diagram.IsHatTau.level G (m 0) s).toAddSubgroup)
        (Diagram.IsHatTau.differential G (m 0)).toAddMonoidHom φ) ∧
      ∃ ψ, IsLevelQuasiIso gQ LQ dQ
        (fun e => (G'.maslovPiece (ZMod 2) e).toAddSubgroup.map
          (Diagram.IsHatTau.varMultiples n' (m' 0)).mkQ.toAddMonoidHom)
        (fun s => (Diagram.IsHatTau.level G' (m' 0) s).toAddSubgroup)
        (Diagram.IsHatTau.differential G' (m' 0)).toAddMonoidHom ψ := by
  obtain ⟨C, i1, i2, gradeC, levelC, dC, hC, ⟨χ, hχ⟩, χ', hχ'⟩ := h
  refine ⟨C × C, inferInstance,
    Module.compHom (C × C) (MvPolynomial.C : ZMod 2 →+* MvPolynomial (Fin 1) (ZMod 2)), _, _, _,
    ?_, ⟨_, (isLevelQuasiIso_cone_mkQ e (m 0)).comp (isLevelQuasiIso_cone_map hC hχ)⟩,
    _, (isLevelQuasiIso_cone_mkQ e' (m' 0)).comp (isLevelQuasiIso_cone_map hC hχ')⟩
  intro s t hst q hq
  exact ⟨hC.level_mono _ _ (fun _ => Int.cast_le.2 (by omega)) hq.1,
    hC.level_mono _ _ (fun _ => Int.cast_le.2 hst) hq.2⟩

/-- **A roof over the hat complexes of diagrams related by moves**, for the variables of any
columns, when the columns of each diagram lie on one component. -/
theorem exists_hatRoof_of_lMoveEquiv {G' : Diagram n'} {lab : Fin n → Fin 1}
    {lab' : Fin n' → Fin 1} (h : G.LMoveEquiv lab G' lab') (hG : ∀ j j', G.comp j = G.comp j')
    (hG' : ∀ j j', G'.comp j = G'.comp j') (i : Fin n) (i' : Fin n') :
    ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Module (ZMod 2) Q) (gQ LQ : ℤ → AddSubgroup Q)
      (dQ : Q →+ Q),
      Monotone LQ ∧
      (∃ φ, IsLevelQuasiIso gQ LQ dQ
        (fun e => (G.maslovPiece (ZMod 2) e).toAddSubgroup.map
          (Diagram.IsHatTau.varMultiples n i).mkQ.toAddMonoidHom)
        (fun s => (Diagram.IsHatTau.level G i s).toAddSubgroup)
        (Diagram.IsHatTau.differential G i).toAddMonoidHom φ) ∧
      ∃ ψ, IsLevelQuasiIso gQ LQ dQ
        (fun e => (G'.maslovPiece (ZMod 2) e).toAddSubgroup.map
          (Diagram.IsHatTau.varMultiples n' i').mkQ.toAddMonoidHom)
        (fun s => (Diagram.IsHatTau.level G' i' s).toAddSubgroup)
        (Diagram.IsHatTau.differential G' i').toAddMonoidHom ψ :=
  exists_hatRoof (m := fun _ => i) (m' := fun _ => i')
    ((Diagram.isMoveInvariant_filteredEquiv (ZMod 2)).of_lMoveEquiv h
      (G.componentEquivFinOne i hG) (fun _ => Subsingleton.elim _ _)
      (G'.componentEquivFinOne i' hG') (fun _ => Subsingleton.elim _ _) (fun _ => i)
      (fun _ => Subsingleton.elim _ _) (fun _ => i') (fun _ => Subsingleton.elim _ _)
      (Grid.isSignFunction_of_two_eq_zero rfl fun _ => 1)
      (Grid.isSignFunction_of_two_eq_zero rfl fun _ => 1))

end GridConcordance
