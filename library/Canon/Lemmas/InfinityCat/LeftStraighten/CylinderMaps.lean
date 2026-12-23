import Canon.Lemmas.InfinityCat.LeftStraighten.Cylinder

/-!
# Maps into the cylinder of a map of families

A map into the total object of the cylinder of `f : F ⟶ G` over the part over `0` is a map to the
total object of `G` and, on the part over `0`, a map to that of `F`, compatible along `f`.

## Main definitions and results

* `InfinityCat.LeftStraighten.Family.cylinderBase`: the member of the source over the part over `0`.
* `Family.exists_cylinderMap`, `Family.cylinder_hom_ext`: the description of maps.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory SSet

namespace InfinityCat.LeftStraighten.Family

variable {B T : SSet.{u}}

/-- A map of families on the member of a total simplex. -/
theorem Hom.app_ofTotal {e e' : Family B} (g : Hom e e') {d : SimplexCategoryᵒᵖ}
    (t : e.total.obj d) {b : B.obj d} (h : t.1 = b) :
    g.app b (e.ofTotal t h) = e'.ofTotal (g.totalMap.app d t) h := by
  subst h
  exact (congrArg (g.app t.1) (e.transport_self rfl t.2)).trans
    (e'.transport_self rfl (g.app t.1 t.2)).symm

/-- Equal simplices of a total object have equal members. -/
theorem ofTotal_congr (e : Family B) {d : SimplexCategoryᵒᵖ} {t t' : e.total.obj d} (ht : t = t')
    {b : B.obj d} (h : t.1 = b) (h' : t'.1 = b) : e.ofTotal t h = e.ofTotal t' h' := by
  subst ht; rfl

variable {τ : T ⟶ Δ[1]} {F : Family (zeroPart τ : SSet.{u})} {G : Family T}
  (f : Hom F (G.pull (zeroPart τ).ι))

/-- The part of the cylinder over the part over `0`. -/
abbrev cylinderZero : (cylinder f).total.Subcomplex :=
  (zeroPart τ).preimage (cylinder f).proj

/-- The member of the source of a member of the cylinder over the part over `0`. -/
def cylinderBase : (cylinderZero f : SSet.{u}) ⟶ F.total :=
  (cylinder f).pullLift (zeroPart τ).ι
    (Subcomplex.lift ((cylinderZero f).ι ≫ (cylinder f).proj) (by
      rintro d _ ⟨t, rfl⟩; exact t.2)) (cylinderZero f).ι rfl ≫ (cylinderZeroIso f).totalMap

/-- Maps into the cylinder are equal if their parts in the target and in the source are. -/
theorem cylinder_hom_ext {K : SSet.{u}} {φ ψ : K ⟶ (cylinder f).total}
    (h : φ ≫ (cylinder f).proj = ψ ≫ (cylinder f).proj)
    (htop : φ ≫ (cylinderToTarget f).totalMap = ψ ≫ (cylinderToTarget f).totalMap)
    (hbase : ∀ {d} (k : K.obj d) (hφ : φ.app d k ∈ (cylinderZero f).obj d)
      (hψ : ψ.app d k ∈ (cylinderZero f).obj d),
      (cylinderBase f).app d ⟨_, hφ⟩ = (cylinderBase f).app d ⟨_, hψ⟩) : φ = ψ := by
  ext d k
  have hk : ∀ {d} (k : K.obj d), (φ.app d k).1 = (ψ.app d k).1 := fun {d} k ↦
    congrArg (fun χ : K ⟶ T ↦ χ.app d k) h
  refine cylinder_total_ext (hk k) ?_ fun {d'} θ w hw ↦ ?_
  · have key : ∀ (t t' : (cylinder f).total.obj d) (e : t.1 = t'.1),
        (cylinderToTarget f).totalMap.app d t = (cylinderToTarget f).totalMap.app d t' →
          G.transport e t.2.top = t'.2.top := by
      rintro ⟨z, v⟩ ⟨z', v'⟩ (rfl : z = z') e
      rw [transport_self]
      exact eq_of_heq (Sigma.mk.inj_iff.1 e).2
    exact key _ _ _ (congrArg (fun χ : K ⟶ G.total ↦ χ.app d k) htop)
  · have hnat : ∀ (χ : K ⟶ (cylinder f).total) (hw : T.map θ (χ.app d k).1 = w.1)
        (hw' : T.map (𝟙 d') (χ.app d' (K.map θ k)).1 = w.1),
        (χ.app d' (K.map θ k)).2.base (𝟙 d') w hw' = (χ.app d k).2.base θ w hw := fun χ hw hw' ↦
      (cylinder_base_eq (NatTrans.naturality_apply χ θ k) rfl w hw').trans
        ((χ.app d k).2.base_congr (Category.comp_id θ) _ _)
    have e₁ : (φ.app d' (K.map θ k)).1 = w.1 :=
      (congrArg (fun χ : K ⟶ T ↦ χ.app d' (K.map θ k)) (rfl : φ ≫ (cylinder f).proj = _)).trans
        ((NatTrans.naturality_apply (φ ≫ (cylinder f).proj) θ k).trans hw)
    have e₂ : (ψ.app d' (K.map θ k)).1 = w.1 := (hk _).symm.trans e₁
    refine (hnat φ hw ((Functor.map_id_apply T _ _).trans e₁)).symm.trans
      (Eq.trans ?_ (hnat ψ _ ((Functor.map_id_apply T _ _).trans e₂)))
    have key : ∀ (t : (cylinder f).total.obj d') (ht : t.1 = w.1)
        (hz : t ∈ (cylinderZero f).obj d'),
        (cylinderBase f).app d' ⟨t, hz⟩ = ⟨w, t.2.base (𝟙 d') w
          ((Functor.map_id_apply T _ _).trans ht)⟩ := by
      rintro ⟨z, v⟩ (rfl : z = w.1) hz
      refine congrArg (fun x ↦ (⟨w, x⟩ : F.total.obj d')) ?_
      exact v.base_congr (Category.id_comp _) _ _
    have m₁ : φ.app d' (K.map θ k) ∈ (cylinderZero f).obj d' :=
      show (φ.app d' (K.map θ k)).1 ∈ (zeroPart τ).obj d' from e₁ ▸ w.2
    have m₂ : ψ.app d' (K.map θ k) ∈ (cylinderZero f).obj d' :=
      show (ψ.app d' (K.map θ k)).1 ∈ (zeroPart τ).obj d' from e₂ ▸ w.2
    have h' := hbase (K.map θ k) m₁ m₂
    rw [key _ e₁ m₁, key _ e₂ m₂] at h'
    exact eq_of_heq (Sigma.mk.inj_iff.1 h').2

/-- A map to the target and, over `0`, a compatible map to the source give a map into the
cylinder. -/
theorem exists_cylinderMap {K : SSet.{u}} (π : K ⟶ T) (a : K ⟶ G.total) (ha : a ≫ G.proj = π)
    (b : ((zeroPart τ).preimage π : SSet.{u}) ⟶ F.total)
    (hb : b ≫ F.proj ≫ (zeroPart τ).ι = ((zeroPart τ).preimage π).ι ≫ π)
    (hab : b ≫ f.totalMap ≫ G.pullMap (zeroPart τ).ι = ((zeroPart τ).preimage π).ι ≫ a) :
    ∃ φ : K ⟶ (cylinder f).total, φ ≫ (cylinder f).proj = π ∧
      φ ≫ (cylinderToTarget f).totalMap = a ∧
      ∀ {d} (k : K.obj d) (hk : k ∈ ((zeroPart τ).preimage π).obj d)
        (hφ : φ.app d k ∈ (cylinderZero f).obj d),
        (cylinderBase f).app d ⟨_, hφ⟩ = b.app d ⟨k, hk⟩ := by
  let toK₀ : ((ofMap π).pull (zeroPart τ).ι).total ⟶ ((zeroPart τ).preimage π : SSet.{u}) :=
    Subcomplex.lift ((ofMap π).pullMap (zeroPart τ).ι ≫ (ofMapIso π).hom) (by
      rintro d _ ⟨⟨w, x⟩, rfl⟩
      change π.app d x.1 ∈ (zeroPart τ).obj d
      rw [x.2]
      exact w.2)
  have hb' : ∀ {d} (x : ((zeroPart τ).preimage π : SSet.{u}).obj d),
      (b.app d x).1.1 = π.app d x.1 :=
    fun {d} x ↦ congrArg (fun χ : ((zeroPart τ).preimage π : SSet.{u}) ⟶ T ↦ χ.app d x) hb
  let b' : Hom ((ofMap π).pull (zeroPart τ).ι) F := Hom.ofTotalMap (toK₀ ≫ b) (by
    ext d ⟨w, x⟩
    exact Subtype.ext ((hb' _).trans x.2))
  let a' : Hom (ofMap π) G := Hom.ofTotalMap ((ofMapIso π).hom ≫ a)
    (by rw [Category.assoc, ha, ofMapIso_hom_comp])
  have hab' : ∀ {d} (w : (zeroPart τ : SSet.{u}).obj d) (v : (ofMap π).Fibre w.1),
      f.app w (b'.app w v) = a'.app w.1 v := fun {d} w v ↦ by
    refine (f.app_ofTotal (b.app d (toK₀.app d ⟨w, v⟩))
      (Subtype.ext ((hb' _).trans v.2))).trans ?_
    refine ((G.pull_transport (zeroPart τ).ι _ _).trans ?_)
    refine G.ofTotal_congr (t := (G.pullMap (zeroPart τ).ι).app d
      (f.totalMap.app d (b.app d (toK₀.app d ⟨w, v⟩)))) ?_ _
      ((congrArg (fun χ : K ⟶ T ↦ χ.app d v.1) ha).trans v.2)
    exact congrArg (fun χ : ((zeroPart τ).preimage π : SSet.{u}) ⟶ G.total ↦
      χ.app d (toK₀.app d ⟨w, v⟩)) hab
  refine ⟨(ofMapIso π).inv ≫ (cylinderLift f a' b' hab').totalMap, ?_, ?_, fun {d} k hk hφ ↦ ?_⟩
  · rw [Category.assoc, Hom.totalMap_proj, ← ofMapIso_hom_comp, Iso.inv_hom_id_assoc]
  · ext d k
    exact G.mk_transport (congrArg (fun χ : K ⟶ T ↦ χ.app d k) ha) _
  · refine Eq.trans ?_ (F.mk_transport (b := (b.app d ⟨k, hk⟩).1) (b' := ⟨π.app d k, hk⟩)
      (Subtype.ext (hb' _)) _)
    refine congrArg (Sigma.mk (⟨π.app d k, hk⟩ : (zeroPart τ : SSet.{u}).obj d)) ?_
    refine F.ofTotal_congr (congrArg (b.app d) (Subtype.ext ?_))
      (Subtype.ext ((hb' _).trans ((ofMap π).act (b := π.app d k)
        (b' := π.app d k) (𝟙 d ≫ 𝟙 d) (by rw [Category.comp_id, Functor.map_id_apply])
        ⟨k, rfl⟩).2)) _
    change K.map (𝟙 d ≫ 𝟙 d) k = k
    rw [Category.comp_id, Functor.map_id_apply]

/-- A member of the cylinder over the part over `0` is determined by its member of the source. -/
theorem cylinderBase_injective (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((cylinderBase f).app d) := by
  intro t t' h
  have key : ∀ s : (cylinderZero f : SSet.{u}).obj d, ((cylinder f).pullMap (zeroPart τ).ι).app d
      ((cylinderZeroIso f).symm.totalMap.app d ((cylinderBase f).app d s)) = s.1 := fun s ↦ by
    refine (congrArg (((cylinder f).pullMap (zeroPart τ).ι).app d)
      (congrArg (Sigma.mk _) (((cylinderZeroIso f).equiv _).symm_apply_apply _))).trans ?_
    exact (cylinder f).mk_transport (b' := (zeroPart τ).ι.app d ⟨s.1.1, s.2⟩) rfl s.1.2
  exact Subtype.ext ((key t).symm.trans ((congrArg (fun x ↦ ((cylinder f).pullMap _).app d
    ((cylinderZeroIso f).symm.totalMap.app d x)) h).trans (key t')))

end InfinityCat.LeftStraighten.Family
