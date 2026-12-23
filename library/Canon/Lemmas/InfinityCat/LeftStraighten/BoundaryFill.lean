import Canon.Lemmas.InfinityCat.LeftStraighten.BoundaryComparison
import Canon.Lemmas.InfinityCat.LeftStraighten.CylinderMaps
import Canon.Lemmas.InfinityCat.LeftStraighten.Extension
import Canon.Lemmas.InfinityCat.LeftStraighten.System
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan

/-!
# Filling left families over the boundary of a simplex along transports

A left family over `S ⊗ ∂Δ[m + 1]` with transports of a simplicial set over `S` along the boundary
of the chains out of `0` extends, exactly, to a left family over `S ⊗ Δ[m + 1]` with transports
along all chains out of `0` that extend the given ones.

The map onto the last fibre given by `exists_boundaryComparison` defines a cylinder over
`S ⊗ Δ[m + 1]`, to which the family over the boundary maps bijectively over the vertices; the
family is extended along this map and the transports are lifted from the cylinder.

## Main results

* `InfinityCat.LeftStraighten.exists_family_of_boundary`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

namespace InfinityCat.LeftStraighten

variable {S B : SSet.{u}} {m : ℕ}

/-- The map of total objects of the map of families given by a map of total objects. -/
theorem Family.Hom.totalMap_ofTotalMap {e e' : Family B} (g : e.total ⟶ e'.total)
    (h : g ≫ e'.proj = e.proj) : (Family.Hom.ofTotalMap g h).totalMap = g := by
  ext d t
  exact e'.mk_transport (congrArg (fun χ : e.total ⟶ B ↦ χ.app d t) h) _

/-- The map to `Δ[1]` sending the last vertex to `1` and the others to `0`. -/
noncomputable def lastIndicator (S : SSet.{u}) (m : ℕ) : S ⊗ Δ[m + 1] ⟶ Δ[1] :=
  snd _ _ ≫ SSet.stdSimplex.map (SimplexCategory.Hom.mk
    ⟨fun k ↦ if k = Fin.last (m + 1) then 1 else 0, fun k l hkl ↦ by
      dsimp only
      split_ifs with hk hl hl
      · exact le_rfl
      · exact absurd (Fin.last_le_iff.1 (hk ▸ hkl)) hl
      · exact Fin.zero_le _
      · exact le_rfl⟩)

/-- The part over `0` is the face opposite to the last vertex. -/
theorem mem_zeroPart_lastIndicator_iff {d : SimplexCategoryᵒᵖ} (z : (S ⊗ Δ[m + 1]).obj d) :
    z ∈ (Family.zeroPart (lastIndicator S m)).obj d ↔ z.2 ∈ (lastFace m).obj d := by
  rw [mem_lastFace_iff]
  refine forall_congr' fun l ↦ ?_
  change (if stdSimplex.asOrderHom z.2 l = Fin.last (m + 1) then (1 : Fin 2) else 0) = 0 ↔ _
  split_ifs with h <;> simp [h]

/-- The inclusion of the part over `0` into the boundary. -/
noncomputable def zeroPartToBoundary (S : SSet.{u}) (m : ℕ) :
    (Family.zeroPart (lastIndicator S m) : SSet.{u}) ⟶ S ⊗ (∂Δ[m + 1] : SSet.{u}) :=
  lift ((Family.zeroPart (lastIndicator S m)).ι ≫ fst _ _)
    (Subcomplex.lift ((Family.zeroPart (lastIndicator S m)).ι ≫ snd _ _) (by
      rintro d _ ⟨z, rfl⟩ h
      obtain ⟨l, hl⟩ := h (Fin.last (m + 1))
      exact (mem_lastFace_iff _).1 ((mem_zeroPart_lastIndicator_iff z.1).1 z.2) l hl))

/-- The inclusion into the boundary, followed by that of the boundary, is the inclusion. -/
theorem zeroPartToBoundary_ι (S : SSet.{u}) (m : ℕ) :
    zeroPartToBoundary S m ≫ S ◁ ∂Δ[m + 1].ι = (Family.zeroPart (lastIndicator S m)).ι :=
  rfl

/-- The last vertex in the boundary. -/
noncomputable def lastInBoundary (m : ℕ) : (∂Δ[m + 1] : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm (Fin.last (m + 1)), fun h ↦ by
    obtain ⟨l, hl⟩ := h 0
    exact Fin.succ_ne_zero (Fin.last m) hl⟩

/-- The fibre over the last vertex of a family over the boundary. -/
noncomputable abbrev lastFibre (e' : Family (S ⊗ (∂Δ[m + 1] : SSet.{u}))) : Family S :=
  e'.pull (lift (𝟙 S) (SSet.const (lastInBoundary m)))

/-- A chain out of `0` over the face opposite to the last vertex is in the boundary. -/
theorem out.mem_boundary_of_maxMap_mem_lastFace {d : SimplexCategoryᵒᵖ}
    {I : (out.{u} (0 : Fin (m + 2))).obj d}
    (h : (out.maxMap 0).app d I ∈ (lastFace m).obj d) : I ∈ (out.boundary (m + 1)).obj d := by
  refine subsetCube.mem_boundary_iff.2 (Or.inl fun hu ↦ ?_)
  have hl : Fin.last (m + 1) ∈ out.mem I (Fin.last _) := by
    rw [← Fin.succ_last, ← out.mem_toCube_iff, hu]
    exact Finset.mem_univ _
  exact (mem_lastFace_iff _).1 h _ (le_antisymm (Fin.le_last _) (out.le_maxHom I hl))

section Fill

variable (e' : Family (S ⊗ (∂Δ[m + 1] : SSet.{u}))) (A : e'.total ⟶ (lastFibre e').total)
  (hA : A ≫ (lastFibre e').proj = e'.proj ≫ fst _ _)

/-- The target of the cylinder: the last fibre at every simplex. -/
noncomputable abbrev fillTarget : Family (S ⊗ (Δ[m + 1] : SSet.{u})) :=
  (lastFibre e').pull (fst S Δ[m + 1])

/-- The source of the cylinder: the family over the face opposite to the last vertex. -/
noncomputable abbrev fillSource : Family (Family.zeroPart (lastIndicator S m) : SSet.{u}) :=
  e'.pull (zeroPartToBoundary S m)

include hA in
/-- A map over `S` to the last fibre as a map from the source to the target of the cylinder. -/
theorem exists_fillHom :
    ∃ f : Family.Hom (fillSource e')
        ((fillTarget e').pull (Family.zeroPart (lastIndicator S m)).ι),
      f.totalMap ≫ (fillTarget e').pullMap _ ≫ (lastFibre e').pullMap _ =
        e'.pullMap _ ≫ A := by
  let l : (fillSource e').total ⟶ (fillTarget e').total := (lastFibre e').pullLift (fst _ _)
    ((fillSource e').proj ≫ (Family.zeroPart (lastIndicator S m)).ι) (e'.pullMap _ ≫ A)
    (by rw [Category.assoc, hA]; rfl)
  refine ⟨Family.Hom.ofTotalMap ((fillTarget e').pullLift _ (fillSource e').proj l
    (Family.pullLift_proj _ _ _ _ _)) (Family.pullLift_proj _ _ _ _ _), ?_⟩
  rw [Family.Hom.totalMap_ofTotalMap, Family.pullLift_pullMap_assoc, Family.pullLift_pullMap]

variable {f : Family.Hom (fillSource e')
    ((fillTarget e').pull (Family.zeroPart (lastIndicator S m)).ι)}
  (hf : f.totalMap ≫ (fillTarget e').pullMap _ ≫ (lastFibre e').pullMap _ = e'.pullMap _ ≫ A)

include hf in
/-- A map to the last fibre and, over the face opposite to the last vertex, a map to the family
over the boundary give a map into the cylinder. -/
theorem exists_fillMap {K : SSet.{u}} (π : K ⟶ S ⊗ Δ[m + 1]) (a : K ⟶ (lastFibre e').total)
    (ha : a ≫ (lastFibre e').proj = π ≫ fst _ _)
    (b : ((Family.zeroPart (lastIndicator S m)).preimage π : SSet.{u}) ⟶ e'.total)
    (hb : b ≫ e'.proj ≫ S ◁ ∂Δ[m + 1].ι = Subcomplex.ι _ ≫ π)
    (hab : b ≫ A = Subcomplex.ι _ ≫ a) :
    ∃ φ : K ⟶ (Family.cylinder f).total, φ ≫ (Family.cylinder f).proj = π ∧
      φ ≫ (Family.cylinderToTarget f).totalMap ≫ (lastFibre e').pullMap _ = a ∧
      ∀ {d} (k : K.obj d) (hk : k ∈ ((Family.zeroPart (lastIndicator S m)).preimage π).obj d)
        (hφ : φ.app d k ∈ (Family.cylinderZero f).obj d),
        (e'.pullMap _).app d ((Family.cylinderBase f).app d ⟨_, hφ⟩) = b.app d ⟨k, hk⟩ := by
  let z : ((Family.zeroPart (lastIndicator S m)).preimage π : SSet.{u}) ⟶
      (Family.zeroPart (lastIndicator S m) : SSet.{u}) :=
    (Family.zeroPart (lastIndicator S m)).fromPreimage π
  have hz : b ≫ e'.proj = z ≫ zeroPartToBoundary S m := by
    have := SSet.mono_whiskerLeft S (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι
    rw [← cancel_mono (S ◁ ∂Δ[m + 1].ι), Category.assoc, Category.assoc, hb, zeroPartToBoundary_ι,
      Subcomplex.fromPreimage_ι]
  let b' := e'.pullLift (zeroPartToBoundary S m) z b hz
  obtain ⟨φ, hφ, hφa, hφb⟩ := Family.exists_cylinderMap f π
    ((lastFibre e').pullLift (fst _ _) π a ha) (Family.pullLift_proj _ _ _ _ _) b'
    (by rw [Family.pullLift_proj_assoc, Subcomplex.fromPreimage_ι])
    (by
      apply (lastFibre e').pull_hom_ext
      · rw [Category.assoc, Category.assoc, Category.assoc, Family.pullLift_proj]
        exact Subcomplex.fromPreimage_ι _ _
      · rw [Category.assoc, Category.assoc, Category.assoc, Family.pullLift_pullMap, hf,
          Family.pullLift_pullMap_assoc, hab])
  refine ⟨φ, hφ, by rw [reassoc_of% hφa, Family.pullLift_pullMap], fun {d} k hk hk' ↦ ?_⟩
  rw [hφb k hk hk']
  exact congrArg (fun ψ : ((Family.zeroPart (lastIndicator S m)).preimage π : SSet.{u}) ⟶ e'.total
    ↦ ψ.app d ⟨k, hk⟩) (e'.pullLift_pullMap _ _ _ hz)

/-- Maps into the cylinder are equal if their parts in the last fibre and in the family over the
boundary are. -/
theorem fill_hom_ext {K : SSet.{u}} {φ ψ : K ⟶ (Family.cylinder f).total}
    (h : φ ≫ (Family.cylinder f).proj = ψ ≫ (Family.cylinder f).proj)
    (htop : φ ≫ (Family.cylinderToTarget f).totalMap ≫ (lastFibre e').pullMap _ =
      ψ ≫ (Family.cylinderToTarget f).totalMap ≫ (lastFibre e').pullMap _)
    (hbase : ∀ {d} (k : K.obj d) (hφ : φ.app d k ∈ (Family.cylinderZero f).obj d)
      (hψ : ψ.app d k ∈ (Family.cylinderZero f).obj d),
      (e'.pullMap _).app d ((Family.cylinderBase f).app d ⟨_, hφ⟩) =
        (e'.pullMap _).app d ((Family.cylinderBase f).app d ⟨_, hψ⟩)) : φ = ψ := by
  refine Family.cylinder_hom_ext f h ?_ fun {d} k hφ hψ ↦ ?_
  · apply (lastFibre e').pull_hom_ext
    · simpa only [Category.assoc, Family.Hom.totalMap_proj] using h
    · simpa only [Category.assoc] using htop
  · refine e'.pull_total_ext _ ?_ (hbase k hφ hψ)
    exact Subtype.ext (congrArg (fun χ : K ⟶ S ⊗ Δ[m + 1] ↦ χ.app d k) h)

/-- The map into the cylinder from the family over the boundary is bijective over the vertices. -/
theorem existsUnique_fill (i : e'.total ⟶ (Family.cylinder f).total)
    (hi : i ≫ (Family.cylinder f).proj = e'.proj ≫ S ◁ ∂Δ[m + 1].ι)
    (hia : i ≫ (Family.cylinderToTarget f).totalMap ≫ (lastFibre e').pullMap _ = A)
    (hib : ∀ {d} (t : e'.total.obj d) (ht : i.app d t ∈ (Family.cylinderZero f).obj d),
      (e'.pullMap _).app d ((Family.cylinderBase f).app d ⟨_, ht⟩) = t)
    (hAlast : ∀ {d} (y : (lastFibre e').total.obj d),
      A.app d ((e'.pullMap _).app d y) = y)
    {d : SimplexCategoryᵒᵖ} (c : (S ⊗ (∂Δ[m + 1] : SSet.{u})).obj d) (k : Fin (m + 2))
    (hc : ∀ l, stdSimplex.asOrderHom c.2.1 l = k)
    (s : (Family.cylinder f).total.obj d) (hs : s.1 = (S ◁ ∂Δ[m + 1].ι).app d c) :
    ∃! t : e'.total.obj d, t.1 = c ∧ i.app d t = s := by
  have hi' : ∀ {d} (t : e'.total.obj d), (i.app d t).1 = (S ◁ ∂Δ[m + 1].ι).app d t.1 :=
    fun {d} t ↦ congrArg (fun χ : e'.total ⟶ S ⊗ Δ[m + 1] ↦ χ.app d t) hi
  have hinj : ∀ {c' : (S ⊗ (∂Δ[m + 1] : SSet.{u})).obj d},
      (S ◁ ∂Δ[m + 1].ι).app d c' = (S ◁ ∂Δ[m + 1].ι).app d c → c' = c := fun h ↦
    Prod.ext (congrArg (fun z : (S ⊗ (Δ[m + 1] : SSet.{u})).obj d ↦ z.1) h)
      (Subtype.ext (congrArg (fun z : (S ⊗ (Δ[m + 1] : SSet.{u})).obj d ↦ z.2) h))
  by_cases hk : k = Fin.last (m + 1)
  · subst hk
    let y : (lastFibre e').total.obj d :=
      ((lastFibre e').pullMap _).app d ((Family.cylinderToTarget f).totalMap.app d s)
    have hy : y.1 = c.1 := congrArg (fun z : (S ⊗ (Δ[m + 1] : SSet.{u})).obj d ↦ z.1) hs
    have hyc : ((e'.pullMap _).app d y).1 = c := Prod.ext hy
      (Subtype.ext (out.stdSimplex_ext fun l ↦ (hc l).symm))
    refine ⟨(e'.pullMap _).app d y, ⟨hyc, ?_⟩, fun t ⟨ht, hts⟩ ↦ ?_⟩
    · have hz : (i.app d ((e'.pullMap _).app d y)).1 = s.1 := by rw [hi', hyc, hs]
      have htop : ((lastFibre e').pullMap _).app d ((Family.cylinderToTarget f).totalMap.app d
          (i.app d ((e'.pullMap _).app d y))) = y :=
        (congrArg (fun χ : e'.total ⟶ (lastFibre e').total ↦ χ.app d ((e'.pullMap _).app d y))
          hia).trans (hAlast y)
      have key : ∀ s' : (Family.cylinder f).total.obj d, s'.1 = s.1 →
          (Family.cylinderToTarget f).totalMap.app d s' =
            (Family.cylinderToTarget f).totalMap.app d s → s' = s := by
        rintro ⟨z, v⟩ (rfl : z = s.1) h
        obtain ⟨z, w⟩ := s
        refine congrArg (Sigma.mk z) ((Family.cylinderTargetBijective f z ?_).1
          (eq_of_heq (Sigma.mk.inj_iff.1 h).2))
        change ¬(if stdSimplex.asOrderHom z.2 0 = Fin.last (m + 1) then (1 : Fin 2) else 0) = 0
        rw [show z = (S ◁ ∂Δ[m + 1].ι).app d c from hs, if_pos]
        · decide
        · exact hc 0
      exact key _ hz ((lastFibre e').pull_total_ext _ hz htop)
    · have h : A.app d t = y := by
        rw [← hia]
        exact congrArg (fun s' ↦ ((lastFibre e').pullMap _).app d
          ((Family.cylinderToTarget f).totalMap.app d s')) hts
      obtain ⟨b, v⟩ := t
      have hb : b = (lift (𝟙 S) (SSet.const (lastInBoundary m))).app d b.1 :=
        Prod.ext rfl (Subtype.ext (out.stdSimplex_ext fun l ↦
          (congrArg (fun b' ↦ stdSimplex.asOrderHom b'.2.1 l) ht).trans (hc l)))
      have e : (e'.pullMap (lift (𝟙 S) (SSet.const (lastInBoundary m)))).app d
          ⟨b.1, e'.transport hb v⟩ = ⟨b, v⟩ := e'.mk_transport hb v
      rw [← e] at h ⊢
      exact congrArg _ ((hAlast _).symm.trans h)
  · have hs₀ : s ∈ (Family.cylinderZero f).obj d := by
      change s.1 ∈ (Family.zeroPart (lastIndicator S m)).obj d
      rw [hs, mem_zeroPart_lastIndicator_iff, mem_lastFace_iff]
      exact fun l hl ↦ hk ((hc l).symm.trans hl)
    let w := (Family.cylinderBase f).app d ⟨s, hs₀⟩
    let t := (e'.pullMap _).app d w
    have htc : t.1 = c := hinj ((congrArg (fun χ : _ ⟶ S ⊗ (Δ[m + 1] : SSet.{u}) ↦ χ.app d w.1)
      (zeroPartToBoundary_ι S m)).trans hs)
    have hit : i.app d t ∈ (Family.cylinderZero f).obj d := by
      change (i.app d t).1 ∈ (Family.zeroPart (lastIndicator S m)).obj d
      rw [hi', htc, ← hs]
      exact hs₀
    refine ⟨t, ⟨htc, ?_⟩, fun t' ⟨_, hts⟩ ↦ ?_⟩
    · refine congrArg Subtype.val (Family.cylinderBase_injective f d
        (a₁ := ⟨i.app d t, hit⟩) (a₂ := ⟨s, hs₀⟩) (e'.pull_total_ext _ ?_ (hib t hit)))
      exact Subtype.ext ((hi' t).trans ((congrArg _ htc).trans hs.symm))
    · subst hts
      exact (hib t' hs₀).symm

end Fill

/-- A map to the last fibre, the identity on it, whose composite with transports along the
boundary extends to all chains out of `0`. -/
theorem exists_lastFibreComparison (e' : Family (S ⊗ (∂Δ[m + 1] : SSet.{u}))) (he' : e'.IsLeft)
    {X : SSet.{u}} (f : X ⟶ S)
    (b : X ⊗ (out.boundary (m + 1) : SSet.{u}) ⟶ e'.total)
    (hb : b ≫ e'.proj ≫ S ◁ ∂Δ[m + 1].ι = f ⊗ₘ ((out.boundary (m + 1)).ι ≫ out.maxMap 0))
    (hbij : ∀ {d : SimplexCategoryᵒᵖ} (t : e'.total.obj d),
      t.1.2.1 = stdSimplex.const (m + 1) 0 d →
        ∃! x, ∀ h, b.app d (x, ⟨out.single 0 d, h⟩) = t) :
    ∃ A : e'.total ⟶ (lastFibre e').total, A ≫ (lastFibre e').proj = e'.proj ≫ fst _ _ ∧
      (∀ {d} (y : (lastFibre e').total.obj d), A.app d ((e'.pullMap _).app d y) = y) ∧
      ∃ w : X ⊗ out.{u} (0 : Fin (m + 2)) ⟶ (lastFibre e').total,
        w ≫ (lastFibre e').proj = fst _ _ ≫ f ∧ (X ◁ (out.boundary (m + 1)).ι) ≫ w = b ≫ A := by
  let El : e'.total.Subcomplex :=
    (lastVertex (m + 1)).preimage (e'.proj ≫ snd _ _ ≫ ∂Δ[m + 1].ι)
  let sl : S ⟶ S ⊗ (∂Δ[m + 1] : SSet.{u}) := lift (𝟙 S) (SSet.const (lastInBoundary m))
  let a : (El : SSet.{u}) ⟶ (lastFibre e').total :=
    e'.pullLift sl (El.ι ≫ e'.proj ≫ fst _ _) El.ι (by
      refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun t ↦ ?_
      exact Prod.ext rfl (Subtype.ext (out.stdSimplex_ext fun l ↦ t.2 l)))
  let V := X ⊗ out.{u} (0 : Fin (m + 1))
  let M := ((out.boundary m).preimage (snd X _)).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  let e : X ⊗ out.{u} (0 : Fin (m + 2)) ≅ V ⊗ Δ[1] :=
    whiskerLeftIso X (out.succIso m) ≪≫ (α_ _ _ _).symm
  have hmem : ∀ {d} (x : X.obj d) (I : (out.{u} (0 : Fin (m + 2))).obj d),
      e.hom.app d (x, I) ∈ M.obj d ↔ I ∈ (out.boundary (m + 1)).obj d := fun {d} x I ↦ by
    rw [out.boundary_succ]
    exact (Subcomplex.mem_unionProd_iff _ _ _).trans (Subcomplex.mem_unionProd_iff _ _ _).symm
  have hinv : ∀ {d} (z : (V ⊗ Δ[1]).obj d), e.hom.app d (e.inv.app d z) = z := fun {d} z ↦
    congrArg (fun φ : V ⊗ Δ[1] ⟶ V ⊗ Δ[1] ↦ φ.app d z) e.inv_hom_id
  have hrange : Subcomplex.range (M.ι ≫ e.inv ≫ snd _ _) ≤ out.boundary (m + 1) := by
    rintro d _ ⟨⟨z, hz⟩, rfl⟩
    refine (hmem (e.inv.app d z).1 _).1 ?_
    exact (hinv z).symm ▸ hz
  let toB : (M : SSet.{u}) ⟶ X ⊗ (out.boundary (m + 1) : SSet.{u}) :=
    lift (M.ι ≫ e.inv ≫ fst _ _) (Subcomplex.lift (M.ι ≫ e.inv ≫ snd _ _) hrange)
  have hsingle : ∀ d, (out.succIso m).inv.app d
      (out.single 0 d, stdSimplex.const.{u} 1 0 d) = out.single 0 d := fun d ↦
    out.eq_single _ fun j ↦ (out.maxHom_succIso_inv_zero _ j).trans
      (congrArg Fin.castSucc (Finset.max'_singleton (0 : Fin (m + 1))))
  have hsingle' : ∀ d, out.single 0 d ∈ (out.boundary.{u} (m + 1)).obj d := fun d ↦
    out.mem_boundary_of_maxMap_mem_lastFace ((mem_lastFace_iff _).2 fun l ↦ by
      rw [out.maxMap_single]
      exact (Fin.succ_ne_zero (Fin.last m)).symm)
  have hmem₀ : ∀ d x, ((x, out.single 0 d), stdSimplex.const.{u} 1 0 d) ∈ M.obj d := fun d x ↦
    (Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inl ((mem_boundary_one_iff_mem_face _).2 (Or.inl (const_mem_face.{u} 0 d))))
  have hbsingle : ∀ d x h, (toB ≫ b).app d ⟨((x, out.single 0 d), stdSimplex.const 1 0 d), h⟩ =
      b.app d (x, ⟨out.single 0 d, hsingle' d⟩) := fun d x _ ↦
    congrArg (b.app d) (Prod.ext rfl (Subtype.ext (hsingle d)))
  have hb' : ∀ d (x : X.obj d) (t : (out.{u} (0 : Fin (m + 1))).obj d)
      (τ : (Δ[1] : SSet.{u}).obj d) h,
      (e'.proj ≫ S ◁ ∂Δ[m + 1].ι).app d ((toB ≫ b).app d ⟨((x, t), τ), h⟩) =
        (f.app d x, (out.maxMap 0).app d ((out.succIso m).inv.app d (t, τ))) := fun d x t τ h ↦
    congrArg (fun φ : X ⊗ (out.boundary (m + 1) : SSet.{u}) ⟶ S ⊗ Δ[m + 1] ↦
      φ.app d (toB.app d ⟨((x, t), τ), h⟩)) hb
  have hbij' : ∀ d (y : e'.total.obj d),
      ((e'.proj ≫ S ◁ ∂Δ[m + 1].ι).app d y).2 = stdSimplex.const (m + 1) 0 d →
      ∃! x, ∀ h, (toB ≫ b).app d ⟨((x, out.single 0 d), stdSimplex.const 1 0 d), h⟩ = y :=
    fun d y hy ↦ (hbij y hy).elim fun x hx hu ↦
      ⟨x, fun h ↦ (hbsingle d x h).trans (hx _),
        fun x' hx' ↦ hu x' fun _ ↦ (hbsingle d x' (hmem₀ d x')).symm.trans (hx' _)⟩
  obtain ⟨A, hA, hAa, w, hw, hwb⟩ := exists_boundaryComparison (he'.pull sl) (p := e'.proj)
    he' a (Family.pullLift_proj _ _ _ _ _) (f := f) (toB ≫ b) hb' hbij'
  refine ⟨A, hA, fun {d} y ↦ ?_, e.hom ≫ w, ?_, ?_⟩
  · have hy : (e'.pullMap sl).app d y ∈ El.obj d := fun _ ↦ rfl
    refine (congrArg (fun φ : (El : SSet.{u}) ⟶ (lastFibre e').total ↦
      φ.app d ⟨_, hy⟩) hAa).trans ?_
    refine e'.pull_total_ext sl rfl ?_
    exact congrArg (fun φ : (El : SSet.{u}) ⟶ e'.total ↦ φ.app d ⟨_, hy⟩)
      (e'.pullLift_pullMap sl _ _ _)
  · rw [Category.assoc, hw]
    rfl
  · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, I⟩ ↦ ?_
    refine (congrArg (fun φ : (M : SSet.{u}) ⟶ (lastFibre e').total ↦
      φ.app d ⟨e.hom.app d (x, I.1), (hmem x I.1).2 I.2⟩) hwb).trans ?_
    have h : e.inv.app d (e.hom.app d (x, I.1)) = (x, I.1) :=
      congrArg (fun φ : X ⊗ out.{u} (0 : Fin (m + 2)) ⟶ X ⊗ out.{u} (0 : Fin (m + 2)) ↦
        φ.app d (x, I.1)) e.hom_inv_id
    have h₁ : (e.inv.app d (e.hom.app d (x, I.1))).1 = x := congrArg (fun z ↦ z.1) h
    have h₂ : (e.inv.app d (e.hom.app d (x, I.1))).2 = I.1 := congrArg (fun z ↦ z.2) h
    exact congrArg (fun z ↦ A.app d (b.app d z)) (Prod.ext h₁ (Subtype.ext h₂))

section Bijective

variable (e' : Family (S ⊗ (∂Δ[m + 1] : SSet.{u})))
  {fH : Family.Hom (fillSource e')
    ((fillTarget e').pull (Family.zeroPart (lastIndicator S m)).ι)}

/-- The map of families given by the map into the cylinder is bijective over constant simplices. -/
theorem exists_bijective_hom (A : e'.total ⟶ (lastFibre e').total)
    (hAlast : ∀ {d} (y : (lastFibre e').total.obj d), A.app d ((e'.pullMap _).app d y) = y)
    (i : e'.total ⟶ (Family.cylinder fH).total)
    (hi : i ≫ (Family.cylinder fH).proj = e'.proj ≫ S ◁ ∂Δ[m + 1].ι)
    (hia : i ≫ (Family.cylinderToTarget fH).totalMap ≫ (lastFibre e').pullMap _ = A)
    (hib : ∀ {d} (t : e'.total.obj d) (ht : i.app d t ∈ (Family.cylinderZero fH).obj d),
      (e'.pullMap _).app d ((Family.cylinderBase fH).app d ⟨_, ht⟩) = t) :
    ∃ θ : Family.Hom e' ((Family.cylinder fH).pull (S ◁ ∂Δ[m + 1].ι)),
      θ.totalMap ≫ (Family.cylinder fH).pullMap _ = i ∧
      ∀ (c : (S ⊗ (∂Δ[m + 1] : SSet.{u})).obj (op ⦋0⦌)) (d : SimplexCategoryᵒᵖ),
        Function.Bijective (θ.app (Family.constSimplex c d)) := by
  let θ : Family.Hom e' ((Family.cylinder fH).pull (S ◁ ∂Δ[m + 1].ι)) :=
    Family.Hom.ofTotalMap ((Family.cylinder fH).pullLift _ e'.proj i hi)
      (Family.pullLift_proj _ _ _ _ _)
  have hθ : θ.totalMap ≫ (Family.cylinder fH).pullMap _ = i := by
    rw [Family.Hom.totalMap_ofTotalMap, Family.pullLift_pullMap]
  refine ⟨θ, hθ, fun c d ↦ ?_⟩
  let c' := Family.constSimplex c d
  have hc : ∀ l, stdSimplex.asOrderHom c'.2.1 l = stdSimplex.asOrderHom c.2.1 0 := fun _ ↦ rfl
  have h := fun s hs ↦ existsUnique_fill e' A i hi hia hib hAlast c' _ hc s hs
  have hi₁ : ∀ v, i.app d ⟨c', v⟩ =
      (⟨(S ◁ ∂Δ[m + 1].ι).app d c', θ.app c' v⟩ : (Family.cylinder fH).total.obj d) := fun v ↦
    (congrArg (fun φ : e'.total ⟶ (Family.cylinder fH).total ↦ φ.app d ⟨c', v⟩) hθ).symm
  refine ⟨fun v v' hv ↦ eq_of_heq (Sigma.mk.inj_iff.1
    ((h _ rfl).unique (y₁ := ⟨c', v⟩) (y₂ := ⟨c', v'⟩) ⟨rfl, hi₁ v⟩
      ⟨rfl, (hi₁ v').trans (congrArg _ hv.symm)⟩)).2, fun u ↦ ?_⟩
  obtain ⟨⟨b₀, v⟩, ⟨rfl, hv⟩, -⟩ := h ⟨_, u⟩ rfl
  exact ⟨v, eq_of_heq (Sigma.mk.inj_iff.1 ((hi₁ v).symm.trans hv)).2⟩

end Bijective

/-- **Filling a family over the boundary**: transports along the boundary of the chains out of `0`
extend to transports along all of them in a left family extending the given one. -/
theorem exists_family_of_boundary (e' : Family (S ⊗ (∂Δ[m + 1] : SSet.{u}))) (he' : e'.IsLeft)
    {X : SSet.{u}} (f : X ⟶ S)
    (b : X ⊗ (out.boundary (m + 1) : SSet.{u}) ⟶ e'.total)
    (hb : b ≫ e'.proj ≫ S ◁ ∂Δ[m + 1].ι = f ⊗ₘ ((out.boundary (m + 1)).ι ≫ out.maxMap 0))
    (hbij : ∀ {d : SimplexCategoryᵒᵖ} (t : e'.total.obj d),
      t.1.2.1 = stdSimplex.const (m + 1) 0 d →
        ∃! x, ∀ h, b.app d (x, ⟨out.single 0 d, h⟩) = t) :
    ∃ (e : Family (S ⊗ Δ[m + 1])) (h : e.pull (S ◁ ∂Δ[m + 1].ι) = e'), e.IsLeft ∧
      ∃ ζ : X ⊗ out.{u} (0 : Fin (m + 2)) ⟶ e.total, ζ ≫ e.proj = f ⊗ₘ out.maxMap 0 ∧
        (X ◁ (out.boundary (m + 1)).ι) ≫ ζ =
          b ≫ eqToHom (congrArg Family.total h.symm) ≫ e.pullMap (S ◁ ∂Δ[m + 1].ι) := by
  obtain ⟨A, hA, hAlast, w, hw, hwb⟩ := exists_lastFibreComparison e' he' f b hb hbij
  obtain ⟨fH, hfH⟩ := exists_fillHom e' A hA
  let π' : e'.total ⟶ S ⊗ Δ[m + 1] := e'.proj ≫ S ◁ ∂Δ[m + 1].ι
  obtain ⟨i, hi, hia, hib⟩ := exists_fillMap e' A hfH π' A
    (by rw [hA]; rfl) (Subcomplex.ι _) rfl rfl
  have hib' : ∀ {d} (t : e'.total.obj d) (ht : i.app d t ∈ (Family.cylinderZero fH).obj d),
      (e'.pullMap _).app d ((Family.cylinderBase fH).app d ⟨_, ht⟩) = t := fun {d} t ht ↦ by
    have e : (i.app d t).1 = π'.app d t :=
      congrArg (fun φ : e'.total ⟶ S ⊗ Δ[m + 1] ↦ φ.app d t) hi
    exact hib t (show π'.app d t ∈ (Family.zeroPart (lastIndicator S m)).obj d from e ▸ ht) ht
  obtain ⟨θ, hθ, hθb⟩ := exists_bijective_hom e' A hAlast i hi hia hib'
  -- transports into the cylinder
  let πK : X ⊗ out.{u} (0 : Fin (m + 2)) ⟶ S ⊗ Δ[m + 1] := f ⊗ₘ out.maxMap 0
  let K₀ := (Family.zeroPart (lastIndicator S m)).preimage πK
  have hK₀ : Subcomplex.range (K₀.ι ≫ snd _ _) ≤ out.boundary (m + 1) := by
    rintro d _ ⟨z, rfl⟩
    exact out.mem_boundary_of_maxMap_mem_lastFace (I := z.1.2)
      ((mem_zeroPart_lastIndicator_iff (πK.app d z.1)).1 z.2)
  let toB : (K₀ : SSet.{u}) ⟶ X ⊗ (out.boundary (m + 1) : SSet.{u}) :=
    lift (K₀.ι ≫ fst _ _) (Subcomplex.lift (K₀.ι ≫ snd _ _) hK₀)
  have htoB : toB ≫ (X ◁ (out.boundary (m + 1)).ι) = K₀.ι := rfl
  obtain ⟨κ, hκ, hκa, hκb⟩ := exists_fillMap e' A hfH πK w (by rw [hw]; rfl) (toB ≫ b)
    (by rw [Category.assoc, hb]; rfl)
    (by rw [Category.assoc, ← hwb, reassoc_of% htoB])
  have hbκ : b ≫ i = (X ◁ (out.boundary (m + 1)).ι) ≫ κ := by
    refine fill_hom_ext e' ?_ ?_ fun {d} xI h₁ h₂ ↦ ?_
    · rw [Category.assoc, hi, Category.assoc, hκ]
      exact hb
    · rw [Category.assoc, hia, Category.assoc, hκa, hwb]
    · obtain ⟨x, I⟩ := xI
      have e : (κ.app d (x, I.1)).1 = πK.app d (x, I.1) :=
        congrArg (fun φ : X ⊗ out.{u} (0 : Fin (m + 2)) ⟶ S ⊗ Δ[m + 1] ↦ φ.app d (x, I.1)) hκ
      have h : πK.app d (x, I.1) ∈ (Family.zeroPart (lastIndicator S m)).obj d := e ▸ h₂
      exact (hib' (b.app d (x, I)) h₁).trans (hκb (x, I.1) h h₂).symm
  have := SSet.mono_whiskerLeft X (out.boundary.{u} (m + 1)).ι
  have := SSet.mono_whiskerLeft S (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι
  obtain ⟨E, hE, hEleft, hlift⟩ := Family.exists_extension (S ◁ ∂Δ[m + 1].ι) he'
    ((he'.pull _).cylinder ((he'.pull _).pull _) fH) θ hθb
  obtain ⟨ζ, hζ, hζb⟩ := hlift (X ◁ (out.boundary (m + 1)).ι) κ b (by rw [hθ, hbκ])
  exact ⟨E, hE, hEleft, ζ, by rw [hζ, hκ], hζb⟩

end InfinityCat.LeftStraighten
